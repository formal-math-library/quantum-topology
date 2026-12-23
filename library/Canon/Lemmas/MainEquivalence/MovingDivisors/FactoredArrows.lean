import Canon.Lemmas.MainEquivalence.MovingDivisors.LoopsOverExtensions
import Canon.Lemmas.MainEquivalence.MovingDivisors.PushLoops
import Canon.Lemmas.MainEquivalence.Push.PrecomposedPushes

/-!
# Loops of arrows that factor through a push

Let `E` be a base change of a bundle `E₀`, and let `p` be a bundle with a push to `E`.  An arrow
from the bundle induced from `E`, off the zeros of a section, has the loops of the push if it agrees
with the arrow of the push on the bundle induced from `E₀`.

## Main results

* `MainEquivalence.TypePush.Push.hasLoops_of_comp_eq`: arrows to a base change of the bundle induced
  from that with the push.
* `MainEquivalence.TypePush.Push.hasLoops_of_baseChange`: the same for a base change of the push.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra
open SatakeTheory.OneLabel SatakeTheory.MainEquivalence
open LanglandsTheory.BunPicard (inducedFunctor)
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

open PartialBundle

/-- Maps into the restriction of a base change are determined by their composites. -/
theorem PartialBundle.restriction_hom_ext {k : CommRingCat.{u}} {S : CommAlgCat.{u} k}
    {U X G : Over (Spec k)} [GrpObj G] {p : U ⟶ (algSpec k).obj (op S)} {v : U ⟶ X}
    {E₀ E : BunPoint X G} (m : E₀ ⟶ E) {f : S ⟶ E.algebra} {Q : PartialBundle p G}
    {n n' : restriction v E f ⟶ Q} (h : n.map = n'.map)
    (h' : n.torsor.hom ≫ E.torsor.pullbackFst _ ≫ m.torsor.hom =
      n'.torsor.hom ≫ E.torsor.pullbackFst _ ≫ m.torsor.hom) : n = n' := by
  obtain ⟨a, ha, b⟩ := n
  obtain ⟨a', ha', b'⟩ := n'
  obtain rfl : a = a' := h
  obtain rfl : b = b' :=
    MapOver.hom_ext_of_comp ((MapOver.ofPullback E.torsor _).comp m.torsor) h'
  rfl

/-- Two composites out of the restriction of a base change agree if they do after a map to it. -/
theorem PartialBundle.restriction_comp_eq {k : CommRingCat.{u}} {S : CommAlgCat.{u} k}
    {U X G : Over (Spec k)} [GrpObj G] {p : U ⟶ (algSpec k).obj (op S)} {v : U ⟶ X}
    {E₀ E : BunPoint X G} (m : E₀ ⟶ E) {f : S ⟶ E.algebra} {A P P' Q : PartialBundle p G}
    {b : restriction v E f ⟶ P} {c : P ⟶ Q} {β : restriction v E f ⟶ P'} {γ : P' ⟶ Q}
    {a : A ⟶ P} {α : A ⟶ P'} {F : A.torsor.tot ⟶ E₀.torsor.tot}
    (h₁ : b.map ≫ c.map = β.map ≫ γ.map) (h₂ : α ≫ γ = a ≫ c)
    (hb : b.torsor.hom ≫ E.torsor.pullbackFst _ ≫ m.torsor.hom = a.torsor.hom ≫ F)
    (hβ : β.torsor.hom ≫ E.torsor.pullbackFst _ ≫ m.torsor.hom = α.torsor.hom ≫ F) :
    b ≫ c = β ≫ γ := by
  have h : c.torsor.hom ≫ a.torsor.hom = γ.torsor.hom ≫ α.torsor.hom :=
    congrArg (fun n => n.torsor.hom) h₂.symm
  refine restriction_hom_ext m h₁ ?_
  change (c.torsor.hom ≫ b.torsor.hom) ≫ _ = (γ.torsor.hom ≫ β.torsor.hom) ≫ _
  rw [Category.assoc, hb, reassoc_of% h, ← hβ, Category.assoc]

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FinitePresentation k H] {X M : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj M] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {π : hopfGroup k H' ⟶ M} [IsMonHom π]
  {c : Contraction (hopfGroup k H')} {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) (j : hopfGroup k H' ⟶ hopfGroup k H) [IsMonHom j]
  {E₀ E : BundlesOfType X π V₀} {m : E₀ ⟶ E} {Z : BundlesOfType X π V} (p : t.Push c Z E)
  {g : E₀.right.algebra ⟶ S} {f : S ⟶ E.right.algebra}
  {Q W : BunPoint X (hopfGroup k H)} {gQ : S ⟶ Q.algebra} {gW : S ⟶ W.algebra}
  {α : s.partBundle ((inducedFunctor X j).obj E₀.right) g ⟶ restriction s.partToCurve Q gQ}
  {β : restriction (p := s.partToBase) s.partToCurve ((inducedFunctor X j).obj E.right) f ⟶
    restriction s.partToCurve Q gQ}
  {γ : restriction (p := s.partToBase) s.partToCurve Q gQ ⟶ restriction s.partToCurve W gW}

/-- **The loops of an arrow that factors through a push** after restriction to the bundle induced
from `E₀`. -/
theorem TypePush.Push.hasLoops_of_comp_eq (hp : f ≫ p.base = r.base ≫ Z.hom.map)
    (hg : g ≫ r.base ≫ Z.hom.map = (p.precomp m).base) (hβ : β.torsor.hom ≫
      ((inducedFunctor X j).obj E.right).torsor.pullbackFst _ ≫
        ((inducedFunctor X j).map m.right).torsor.hom =
          α.torsor.hom ≫ (s.partBundleFst ((inducedFunctor X j).obj E₀.right) g).hom)
    (n : (inducedFunctor X j).obj Z.right ⟶ W) (hn : (r.base ≫ Z.hom.map) ≫ n.map = gW)
    (h₁ : p.base ≫ n.map = β.map ≫ γ.map)
    (h₂ : α ≫ γ = (p.precomp m).inducedArrow r j hg ≫ restrictionMap s.partToCurve n hn)
    {J : Type u} [Fintype J] {F : J → FramedPoint E.right}
    {a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) p.base.hom))
      (E.right.torsor.pullback (offToBase _ p.base.hom)) Z.right.torsor}
    (ha : p.map.IsOffMap _ a) {l : J → LoopGroup k H Z.right.algebra}
    (hl : ∀ i, ((F i).induced j).HasClass ((⟨p.base.hom, Z.right.torsor, a⟩ :
      Modification _ (fun i => (F i).point) E.right.torsor).induced j)
        (loopTorsorClass k H _ (l i))) :
    HasLoops (β ≫ γ) (fun i => (F i).induced j)
      fun i => (DiscChange.ofUnit n.map 1).loops H (l i) := by
  let T := ((inducedFunctor X j).obj E.right).torsor
  have hw : familyPullbackMap s.partToBase p.base hp ≫ s.partMap f =
      s.partMap (r.base ≫ Z.hom.map) ≫ X ◁ (algSpec (.of k)).map p.base.op :=
    familyPullbackMap_toCurve _ _ _
  let b : restriction (p := s.partToBase) s.partToCurve ((inducedFunctor X j).obj E.right) f ⟶
      restriction s.partToCurve ((inducedFunctor X j).obj Z.right) (r.base ≫ Z.hom.map) :=
    ⟨p.base, hp, (MapOver.ofPullback T (s.partMap f)).lift (inducedRestriction j (p.toPushed r)) _
      hw⟩
  have hb : b.torsor.hom ≫ T.pullbackFst _ = (inducedRestriction j (p.toPushed r)).hom :=
    MapOver.lift_hom_fst _ _ _ hw
  have hL := (p.hasLoops_induced r j (β := b) rfl hb ha hl).comp_restrictionMap n hn
  have e : b ≫ restrictionMap s.partToCurve n hn = β ≫ γ := by
    refine PartialBundle.restriction_comp_eq ((inducedFunctor X j).map m.right) h₁ h₂ ?_ hβ
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hb)).trans
      ((p.inducedRestriction_precomp r j m).symm.trans (s.partBundleHom_fst
        (E := (inducedFunctor X j).obj E₀.right) hg
          (inducedRestriction j ((p.precomp m).toPushed r))).symm)
  exact e ▸ hL

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
theorem TypePush.Push.inducedArrow_congr {p q : t.Push c Z E₀} (e : p = q)
    (h : g ≫ r.base ≫ Z.hom.map = p.base) (h' : g ≫ r.base ≫ Z.hom.map = q.base) :
    p.inducedArrow r j h = q.inducedArrow r j h' := by
  subst e
  rfl

/-- The loops of an arrow that factors through a base change of a push. -/
theorem TypePush.Push.hasLoops_of_baseChange {Z' : BundlesOfType X π V} (o : Z ⟶ Z')
    {p' : t.Push c Z' E} (hp' : p.baseChange o = p') (hp : f ≫ p.base = r.base ≫ Z.hom.map)
    (hg : g ≫ r.base ≫ Z.hom.map = (p.precomp m).base)
    (hg' : g ≫ r.base ≫ Z'.hom.map = (p'.precomp m).base) (hβ : β.torsor.hom ≫
      ((inducedFunctor X j).obj E.right).torsor.pullbackFst _ ≫
        ((inducedFunctor X j).map m.right).torsor.hom =
          α.torsor.hom ≫ (s.partBundleFst ((inducedFunctor X j).obj E₀.right) g).hom)
    (n : (inducedFunctor X j).obj Z'.right ⟶ W) (hn : (r.base ≫ Z'.hom.map) ≫ n.map = gW)
    (h₁ : p'.base ≫ n.map = β.map ≫ γ.map)
    (h₂ : α ≫ γ = (p'.precomp m).inducedArrow r j hg' ≫ restrictionMap s.partToCurve n hn)
    {J : Type u} [Fintype J] {F : J → FramedPoint E.right}
    {a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) p.base.hom))
      (E.right.torsor.pullback (offToBase _ p.base.hom)) Z.right.torsor}
    (ha : p.map.IsOffMap _ a) {l : J → LoopGroup k H Z.right.algebra}
    (hl : ∀ i, ((F i).induced j).HasClass ((⟨p.base.hom, Z.right.torsor, a⟩ :
      Modification _ (fun i => (F i).point) E.right.torsor).induced j)
        (loopTorsorClass k H _ (l i))) :
    HasLoops (β ≫ γ) (fun i => (F i).induced j)
      fun i => (DiscChange.ofUnit (o.right.map ≫ n.map) 1).loops H (l i) := by
  subst hp'
  have hz : (r.base ≫ Z.hom.map) ≫ o.right.map = r.base ≫ Z'.hom.map :=
    (Category.assoc _ _ _).trans
      (congrArg (r.base ≫ ·) (congrArg (fun n => n.map) (StructuredArrow.w o)))
  have hn' : (r.base ≫ Z.hom.map) ≫ ((inducedFunctor X j).map o.right ≫ n).map = gW :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ n.map) hz).trans hn)
  refine p.hasLoops_of_comp_eq r j hp hg hβ ((inducedFunctor X j).map o.right ≫ n) hn' ?_ ?_ ha hl
  · exact (Category.assoc _ _ _).symm.trans h₁
  · refine h₂.trans ?_
    rw [restrictionMap_comp _ _ _ hz hn hn', ← Category.assoc]
    have e := p.baseChange_precomp m o
    exact congrArg (· ≫ _) ((TypePush.Push.inducedArrow_congr r j e.symm hg' _).trans
      ((p.precomp m).inducedArrow_comp r j o hg
        (hg'.trans (congrArg TypePush.Push.base e).symm) hz).symm)

end MainEquivalence

end
