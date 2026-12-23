import Canon.Lemmas.MainEquivalence.Push.Composites
import Canon.Lemmas.MainEquivalence.Push.PushClasses

/-!
# Classes of composites of pushes

Let `Y` be the push of a bundle `Z` for a cocharacter `λ`, and `E` that of `Y` for `ν`, along the
same section. Then `Z` and `Y` are modifications of `E` at the zeros of the section. At each zero
there is one arc `g` for both: if the section is `t ^ n`, the classes are those of the loops
`g (λ ν) (t) ^ n` and `g ν (t) ^ n`.

## Main result

* `MainEquivalence.TypePush.Push.exists_hasClass_trans`: the classes.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.MainEquivalence SatakeTheory.OpenWindow

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

/-- The classes at one zero of a bundle with two pushes, of the second one. -/
theorem exists_hasClass_of_isComposite {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {P : BunPoint X (hopfGroup k H)} {A B : CommAlgCat.{u} k}
    {φ₀ : P.algebra →ₐ[k] A} {f : A ⟶ B} {φ₁ : P.algebra →ₐ[k] B} (hφ : f.hom.comp φ₀ = φ₁)
    {S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A)}
    {S' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme B)}
    {L : SchemeTorsor (lineUnits k) (X ⊗ testScheme B)} {s : SectionOfLine L}
    {L₀ : SchemeTorsor (lineUnits k) (X ⊗ testScheme A)} {s₀ : SectionOfLine L₀}
    {c₁ c c₀ : Contraction (hopfGroup k H)} {l : MapOver (X ◁ algHomEquivSpec f.hom) L L₀}
    (hl : l.hom ≫ s₀.toFun = s.toFun) {m : PushMap c s S' (X ◁ algHomEquivSpec f.hom) S}
    {m₀ : PushMap c₀ s₀ S (X ◁ algHomEquivSpec φ₀) P.torsor}
    {m₁ : PushMap c₁ s S' (X ◁ algHomEquivSpec φ₁) P.torsor} (hm₁ : m.toPairs l ≫ m₀.hom = m₁.hom)
    {I : Type u} [Fintype I] (F : I → FramedPoint P) (hF : AreApart fun i => (F i).point)
    {n : I → ℕ} (hs : ∀ i, (F i).HasOrder φ₁ s (n i))
    {a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) φ₁))
      (P.torsor.pullback (offToBase _ φ₁)) S'} (ha : m₁.IsOffMap _ a)
    {b : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) φ₀))
      (P.torsor.pullback (offToBase _ φ₀)) S} (hb : m₀.IsOffMap _ b)
    {ν₁ ν₀ : H →ₐc[k] AddMonoidAlgebra k ℤ} (hν₁ : c₁.cocharacter = groupMap ν₁)
    (hν₀ : c₀.cocharacter = groupMap ν₀) (i : I)
    (σ : PointSection (⟨B, S'⟩ : BunPoint X (hopfGroup k H)) (movedPoint (F i).point φ₁)) :
    ∃ g : ArcGroup k H B, (F i).HasClass (⟨φ₁, S', a⟩ : Modification _ _ P.torsor)
        (loopTorsorClass k H _ (ArcGroup.toLoopGroup k H _ g *
          constantLoop k H _ (AffineGrassmannian.tPow k H ν₁ ^ n i))) ∧
      ∀ x, (F i).HasClass (⟨φ₀, S, b⟩ : Modification _ _ P.torsor) x →
        (torsorGrassmannian (hopfGroup k H)).map f x = loopTorsorClass k H _
          (ArcGroup.toLoopGroup k H _ g *
            constantLoop k H _ (AffineGrassmannian.tPow k H ν₀ ^ n i)) := by
  subst hφ
  obtain ⟨g, x, hx, hn, hg⟩ := (hs i).exists_arc m₁ σ
  refine ⟨g, hasClass_of_isPush F hF hν₁ (.refl ⟨f.hom.comp φ₀, S', a⟩) @ha i
    (hx.trans ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) Modification.whiskerLeft_algHomEquivSpec_id.symm))) hn hg, fun y hy => ?_⟩
  have hN := Modification.isPush_push (⟨φ₀, S, b⟩ : Modification _ _ P.torsor) f.hom
  refine (existsUnique_hasClass F hF _ i).unique (hy.map hN) (hasClass_of_isPush F hF hν₀ hN @hb i
    (x := x ≫ m.toPairs l) ?_ ((congrArg lineMonoidEquiv (m.comp_toPairs_snd l hl x)).trans hn) ?_)
  · rw [Category.assoc, SchemeTorsor.prod_proj, m.toPairs_fst_assoc, m.hom_proj,
      ← Category.assoc, hx]
    rfl
  · exact hg.trans (congrArg (puncturedDiscInclusion k B ≫ ·)
      ((congrArg (x ≫ ·) hm₁.symm).trans (Category.assoc x _ _).symm))

end SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X M : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj M] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {π : hopfGroup k H ⟶ M} [IsMonHom π]
  {c₁ c c₀ : Contraction (hopfGroup k H)} {c₁' c' c₀' : Contraction M} {V V₀ V₁ : BunPoint X M}
  {t : TypePush c' V V₀} {t₀ : TypePush c₀' V₀ V₁} {h' : c₁'.IsComposite c' c₀'}
  {l : MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line}
  {hl : l.hom ≫ t₀.sec.toFun = t.sec.toFun}

/-- **The classes of a bundle and of its push**, for one frame. -/
theorem TypePush.Push.exists_hasClass_trans {Z : BundlesOfType X π V} {Y : BundlesOfType X π V₀}
    {E : BundlesOfType X π V₁} (p : t.Push c Z Y) (q : t₀.Push c₀ Y E) (h : c₁.IsComposite c c₀)
    {p' : (t.trans h' t₀ l hl).Push c₁ Z E} (hp : p.trans h q = p') {I : Type u} [Fintype I]
    (F : I → FramedPoint E.right) (hF : AreApart fun i => (F i).point) {n : I → ℕ}
    (hs : ∀ i, (F i).HasOrder p'.base.hom
      (t.sec.pullback (X ◁ (algSpec (.of k)).map Z.hom.map.op)) (n i))
    {a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) p'.base.hom))
      (E.right.torsor.pullback (offToBase _ p'.base.hom)) Z.right.torsor}
    (ha : p'.map.IsOffMap _ a)
    {b : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) q.base.hom))
      (E.right.torsor.pullback (offToBase _ q.base.hom)) Y.right.torsor}
    (hb : q.map.IsOffMap _ b) {ν₁ ν₀ : H →ₐc[k] AddMonoidAlgebra k ℤ}
    (hν₁ : c₁.cocharacter = groupMap ν₁) (hν₀ : c₀.cocharacter = groupMap ν₀) (i : I)
    (σ : PointSection Z.right (movedPoint (F i).point p'.base.hom)) :
    ∃ g : ArcGroup k H Z.right.algebra,
      (F i).HasClass (⟨_, _, a⟩ : Modification _ _ E.right.torsor) (loopTorsorClass k H _
        (ArcGroup.toLoopGroup k H _ g *
          constantLoop k H _ (AffineGrassmannian.tPow k H ν₁ ^ n i))) ∧
      ∀ x, (F i).HasClass (⟨_, _, b⟩ : Modification _ _ E.right.torsor) x →
        (torsorGrassmannian (hopfGroup k H)).map p.base x = loopTorsorClass k H _
          (ArcGroup.toLoopGroup k H _ g *
            constantLoop k H _ (AffineGrassmannian.tPow k H ν₀ ^ n i)) := by
  subst hp
  exact exists_hasClass_of_isComposite (f := p.base) (S := Y.right.torsor) (S' := Z.right.torsor)
    rfl (p.restrict_hom_toFun hl) (m := p.map) (m₀ := q.map) (m₁ := (p.trans h q).map) rfl F hF hs
    @ha @hb hν₁ hν₀ i σ

end MainEquivalence

end
