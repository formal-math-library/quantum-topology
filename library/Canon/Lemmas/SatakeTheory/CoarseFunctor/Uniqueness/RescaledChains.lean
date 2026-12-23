import Canon.LanglandsStatement.GlobalAutomorphicPoints

/-!
# Chains for two identifications of the ratios of a line

Two identifications `χ`, `χ'` of the ratios of a line with the relative determinants give two
categories of chains with roots.  On the chains with at most one colour over reduced algebras they
are the same as soon as the unit between `χ` and `χ'` has natural square roots there: multiply the
root of a map to discs by the square root.  With more colours the square roots would have to be
multiplicative.

## Main definitions

* `SatakeTheory.CoarseFunctor.RatioRoots χ χ'`: natural square roots of the unit.
* `SatakeTheory.CoarseFunctor.RatioRoots.rescaleFunctor`: the functor between the chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement TensorProduct

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- Square roots of the unit between two identifications of the ratios of a line, natural in the
chains with at most one colour over reduced algebras. -/
structure RatioRoots (χ χ' : RatioFamily.{u, w} L) where
  /-- The square root. -/
  unit {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
    (f : CrossChain A B) (D : RootSet B.chain.operation) : (B.chain.algebra)ˣ
  ratio_eq {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
    (f : CrossChain A B) (D : RootSet B.chain.operation) :
    A.operation.src.points.index.card ≤ 1 → IsReduced B.chain.algebra →
      ∀ a : f.LineRatio L D.before D.after rfl rfl, χ' f D a = (unit f D * unit f D) • χ f D a
  map_unit {A A' : GlobalChain.{u, w} X (hopfGroup k H)}
    {B B' : ColourChain.{u, w} X (hopfGroup k H)} {f : CrossChain A B} {f' : CrossChain A' B'}
    {a : A ⟶ A'} {h : B ⟶ B'} (_ : f.postcomp h = f'.precomp a) {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (_ : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D') :
    A.operation.src.points.index.card ≤ 1 → A'.operation.src.points.index.card ≤ 1 →
      IsReduced B.chain.algebra → IsReduced B'.chain.algebra →
        (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (unit f D : B.chain.algebra) =
          unit f' D'

namespace RatioRoots

variable {χ χ' : RatioFamily.{u, w} L} (W : RatioRoots χ χ') {A : RootedGlobalChain.{u, w} L}
  {B : RootedColourChain.{u, w} k H X}

/-- The roots of a map of chains multiplied by the square roots of the unit. -/
abbrev rescale (hχ' : IsDetRatio χ') (f : RootedCrossChain χ A B)
    (hA : A.chain.operation.src.points.index.card ≤ 1)
    (hB : IsReduced B.colourChain.chain.algebra)
    (hs : ∀ {D₁ D₂ D₃ : RootSet B.colourChain.chain.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃) :
    RootedCrossChain χ' A B where
  chain := f.chain
  root D := W.unit f.chain D • f.root D
  span_root D := top_unique <| (f.span_root D).ge.trans <| Submodule.span_le.2 <| by
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, ← inv_smul_smul (W.unit f.chain D) (f.root D x)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  root_square D u v a h := by
    refine Eq.trans ?_ (W.ratio_eq f.chain D hA hB a).symm
    rw [← f.root_square D u v a h]
    exact (congrArg (B.square D) (TensorProduct.smul_tmul_smul _ _ _ _)).trans
      (map_smul (B.square D) _ _)
  root_mul h := (hs h).elim

variable {A' : RootedGlobalChain.{u, w} L} {B' : RootedColourChain.{u, w} k H X}

theorem unit_precomp (g : A' ⟶ A)
    (f : CrossChain A.chain B.colourChain) (hA : A.chain.operation.src.points.index.card ≤ 1)
    (hA' : A'.chain.operation.src.points.index.card ≤ 1)
    (hB : IsReduced B.colourChain.chain.algebra) (D : RootSet B.colourChain.chain.operation) :
    W.unit (f.precomp g.chain) D = W.unit f D := by
  have h := W.map_unit (f := f.precomp g.chain) (f' := f) (a := g.chain)
    (h := 𝟙 B.colourChain) (CrossChain.postcomp_id _) (RootSet.isComap_id_iff.2 (rfl : D = D))
    hA' hA hB hB
  exact Units.ext h

omit W in
theorem ext_root {c : CrossChain A.chain B.colourChain}
    {r r' : ∀ D, c.RootRatio D →ₛₗ[c.map.hom.toRingHom] B.rootModule D} {s s' q q' m m' d d'}
    (h : ∀ D u, r D u = r' D u) :
    (⟨c, r, s, q, m, d⟩ : RootedCrossChain χ A B) = ⟨c, r', s', q', m', d'⟩ := by
  obtain rfl : r = r' := funext fun D => LinearMap.ext (h D)
  rfl

theorem rescale_precomp (hχ : IsDetRatio χ) (hχ' : IsDetRatio χ') (g : A' ⟶ A)
    (f : RootedCrossChain χ A B) (hA : A.chain.operation.src.points.index.card ≤ 1)
    (hA' : A'.chain.operation.src.points.index.card ≤ 1)
    (hB : IsReduced B.colourChain.chain.algebra)
    (hs : ∀ {D₁ D₂ D₃ : RootSet B.colourChain.chain.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃) :
    W.rescale hχ' (f.precomp g hχ) hA' hB hs = (W.rescale hχ' f hA hB hs).precomp g hχ' := by
  with_reducible refine ext_root fun D u => ?_
  exact congrArg (fun t => t • f.root D (f.chain.transferRatio g D u))
    (W.unit_precomp g f.chain hA hA' hB D)

theorem unit_postcomp (f : CrossChain A.chain B.colourChain) (h : B ⟶ B')
    (hA : A.chain.operation.src.points.index.card ≤ 1)
    (hB : IsReduced B.colourChain.chain.algebra) (hB' : IsReduced B'.colourChain.chain.algebra)
    {D : RootSet B.colourChain.chain.operation} {D' : RootSet B'.colourChain.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation
      (ColourChain.Hom.chain (RootedColourChain.Hom.colourChain h))) D D') :
    (ChainPoint.Hom.map (ColourChain.Hom.chain (RootedColourChain.Hom.colourChain h))).hom
      (W.unit f D : B.colourChain.chain.algebra) =
        W.unit (f.postcomp (RootedColourChain.Hom.colourChain h)) D' :=
  W.map_unit (f := f) (f' := f.postcomp (RootedColourChain.Hom.colourChain h)) (a := 𝟙 A.chain)
    (h := RootedColourChain.Hom.colourChain h) (CrossChain.precomp_id _).symm hD hA hA hB hB'

theorem rescale_postcomp (hχ : IsDetRatio χ) (hχ' : IsDetRatio χ') (f : RootedCrossChain χ A B)
    (h : B ⟶ B') (hA : A.chain.operation.src.points.index.card ≤ 1)
    (hB : IsReduced B.colourChain.chain.algebra) (hB' : IsReduced B'.colourChain.chain.algebra)
    (hs : ∀ {D₁ D₂ D₃ : RootSet B.colourChain.chain.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (hs' : ∀ {D₁ D₂ D₃ : RootSet B'.colourChain.chain.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃) :
    W.rescale hχ' (f.postcomp hχ h) hA hB' hs' = (W.rescale hχ' f hA hB hs).postcomp hχ' h := by
  with_reducible refine ext_root fun D u => ?_
  have e := W.unit_postcomp f.chain h hA hB hB' (RootSet.isComap_comap _ D)
  let φ := RootedChainPoint.Hom.root (RootedColourChain.Hom.point h) (RootSet.isComap_comap _ D)
  let z := f.root _ (f.chain.pullRatio (RootedColourChain.Hom.colourChain h)
    (RootSet.isComap_comap _ D) u)
  refine Eq.trans ?_ (map_smulₛₗ φ (W.unit f.chain _ : B.colourChain.chain.algebra) z).symm
  exact congrArg (fun t : B'.colourChain.chain.algebra => t • φ z) e.symm

end RatioRoots

/-- A run of steps of one colour is not the union of two runs. -/
theorem not_isSplit {ρ : FactorisationOperation.{w}} (h : ρ.src.index.card ≤ 1)
    {D₁ D₂ D₃ : RootSet ρ} : ¬ RootSet.IsSplit D₁ D₂ D₃ := fun hs => by
  have := Fin.subsingleton_iff_le_one.2 h
  obtain ⟨a, ha⟩ := D₁.nonempty
  obtain ⟨b, hb⟩ := D₂.nonempty
  exact Set.disjoint_left.1 hs.disjoint ha (Subsingleton.elim b a ▸ hb)

/-- At most one colour acts in the chain, and its algebra is reduced. -/
def IsOneColoured {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ) :
    ObjectProperty (HeckeChain χ hχ) := fun c =>
  ((HeckeChain.toBase χ hχ).obj c).1.src.points.index.card ≤ 1 ∧
    IsReduced ((HeckeChain.toBase χ hχ).obj c).2

namespace RatioRoots

variable {χ χ' : RatioFamily.{u, u + 1} L} (W : RatioRoots χ χ') (hχ : IsDetRatio χ)
  (hχ' : IsDetRatio χ')

theorem not_isSplit_of_isOneColoured {B : RootedColourChain.{u, u + 1} k H X}
    (h : IsOneColoured hχ (.right (.inl B)))
    {D₁ D₂ D₃ : RootSet B.colourChain.chain.operation} : ¬ RootSet.IsSplit D₁ D₂ D₃ :=
  not_isSplit (B.operation_eq ▸ h.1)

/-- The chains for `χ` with at most one colour as chains for `χ'`. -/
def rescaleFunctor : (IsOneColoured hχ).FullSubcategory ⥤ HeckeChain χ' hχ' where
  obj c := match c with
    | ⟨.left A, _⟩ => .left A
    | ⟨.right B, _⟩ => .right B
  map {c c'} f := match c, c', f with
    | ⟨.left _, _⟩, ⟨.left _, _⟩, f => f.hom
    | ⟨.left _, h⟩, ⟨.right (.inl _), h'⟩, f =>
      W.rescale hχ' f.hom h.1 h'.2 (not_isSplit_of_isOneColoured hχ h')
    | ⟨.left _, _⟩, ⟨.right (.inr _), _⟩, f => f.hom
    | ⟨.right _, _⟩, ⟨.right _, _⟩, f => f.hom
    | ⟨.right _, _⟩, ⟨.left _, _⟩, f => PEmpty.elim f.hom
  map_id c := by
    obtain ⟨A | B, _⟩ := c <;> rfl
  map_comp {c c' c''} f g := by
    obtain ⟨A | B, hc⟩ := c <;> obtain ⟨A' | B', hc'⟩ := c' <;> obtain ⟨A'' | B'', hc''⟩ := c'' <;>
      first
        | exact PEmpty.elim f.hom
        | exact PEmpty.elim g.hom
        | rfl
        | skip
    · obtain B'' | s := B''
      · exact W.rescale_precomp hχ hχ' f.hom g.hom hc'.1 hc.1 hc''.2 _
      · rfl
    · obtain B' | s' := B' <;> obtain B'' | s'' := B''
      · exact W.rescale_postcomp hχ hχ' f.hom g.hom.down hc.1 hc'.2 hc''.2 _ _
      · exact PEmpty.elim g.hom
      · exact PEmpty.elim g.hom
      · rfl

/-- The operations and the algebras stay. -/
theorem rescaleFunctor_toBase : W.rescaleFunctor hχ hχ' ⋙ HeckeChain.toBase χ' hχ' =
    (IsOneColoured hχ).ι ⋙ HeckeChain.toBase χ hχ := by
  refine CategoryTheory.Functor.hext (fun ⟨c, _⟩ => by rcases c with A | B <;> rfl) ?_
  rintro ⟨A | B, h⟩ ⟨A' | B', h'⟩ f
  · exact HEq.rfl
  · rcases B' with B' | s <;> exact HEq.rfl
  · exact PEmpty.elim f.hom
  · exact HEq.rfl

/-- The square roots of the inverse unit. -/
def symm : RatioRoots χ' χ where
  unit f D := (W.unit f D)⁻¹
  ratio_eq f D hA hB a := by
    rw [W.ratio_eq f D hA hB a, ← mul_smul]
    simp
  map_unit {_ _ _ _ f f' _ h} e {D D'} hD hA hA' hB hB' :=
    congrArg Units.val (congrArg Inv.inv (Units.ext (W.map_unit e hD hA hA' hB hB') :
      Units.map ((ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom : _ →* _) (W.unit f D) =
        W.unit f' D'))

theorem symm_symm : W.symm.symm = W := by
  obtain ⟨f, _, _⟩ := W
  have h : (fun {A B} a D => ((f (A := A) (B := B) a D)⁻¹)⁻¹) = @f := by
    funext A B a D
    exact inv_inv _
  unfold symm
  congr

theorem symm_rescale {A : RootedGlobalChain.{u, u + 1} L} {B : RootedColourChain.{u, u + 1} k H X}
    (f : RootedCrossChain χ A B) (hA : A.chain.operation.src.points.index.card ≤ 1)
    (hB : IsReduced B.colourChain.chain.algebra)
    (hs : ∀ {D₁ D₂ D₃ : RootSet B.colourChain.chain.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃) :
    W.symm.rescale hχ (W.rescale hχ' f hA hB hs) hA hB hs = f := by
  obtain ⟨c, r, _, _, _⟩ := f
  exact ext_root fun D u => inv_smul_smul (W.unit c D) (r D u)

theorem isOneColoured_rescaleFunctor (c : (IsOneColoured hχ).FullSubcategory) :
    IsOneColoured hχ' ((W.rescaleFunctor hχ hχ').obj c) := by
  obtain ⟨A | B, h⟩ := c <;> exact h

/-- Multiplication by the square roots and by their inverses changes nothing. -/
theorem lift_rescaleFunctor : (IsOneColoured hχ').lift (W.rescaleFunctor hχ hχ')
    (W.isOneColoured_rescaleFunctor hχ hχ') ⋙ W.symm.rescaleFunctor hχ' hχ =
      (IsOneColoured hχ).ι := by
  refine CategoryTheory.Functor.hext (fun ⟨c, _⟩ => by rcases c with A | B <;> rfl) ?_
  rintro ⟨A | B, h⟩ ⟨A' | B', h'⟩ f
  · exact HEq.rfl
  · rcases B' with B' | s
    · exact heq_of_eq (W.symm_rescale hχ hχ' f.hom h.1 h'.2 (not_isSplit_of_isOneColoured hχ h'))
    · exact HEq.rfl
  · exact PEmpty.elim f.hom
  · exact HEq.rfl

end RatioRoots

end SatakeTheory.CoarseFunctor
