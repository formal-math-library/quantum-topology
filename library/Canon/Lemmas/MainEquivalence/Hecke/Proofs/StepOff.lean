import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BottomModification
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.CutOnDisc

/-!
# The first modification of a chain and the move on a disc

The first modification of a chain compares its first bundle with a later one off the moving points.
On the disc at such a point, two sections of these bundles that the modification takes to each
other up to a loop are moved to each other by this loop.

## Main results

* `SatakeTheory.MainEquivalence.comp_off_hom`: the modification at a point of the bundle of a part.
* `SatakeTheory.MainEquivalence.isMove_of_off`: the move on the disc.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {V W U : GlobalChain.{u, u + 1} X G}

/-- The map of the bundle at a node of a part to that at a cut of the whole, in two steps. -/
theorem sourceMap_eq (f : GlobalChain.Hom W U) (d : GlobalCut W.operation)
    (N : GlobalNode U.operation) (h : d.1 ≤ N.lift f.operation) :
    (sourceMap f d N h).hom = (f.torsor N).hom ≫ (nodeToCut (d := d) h).hom := by
  refine cutBundle_hom_ext W d (sourceMap f d N h)
    ((f.torsor N).comp (nodeToCut (d := d) h)) ?_ ?_
  · exact (GlobalNode.domainHom_ι _ _ _ _ _).symm
  · refine (sourceMap_hom_fst f d N h).trans ?_
    refine ((congrArg ((f.torsor N).hom ≫ ·) (nodeToCut_fst (d := d) h)).symm.trans ?_)
    exact (Category.assoc _ _ _).symm

variable {I : Type u} [Fintype I] {f : GlobalChain.Hom W U} {g : GlobalChain.Hom V U} [IsIso f.map]
  {d d' : GlobalCut W.operation} {c : GlobalCut V.operation} {N : GlobalNode U.operation}
  {h₁ : c.1 ≤ N.lift g.operation} {h₂ : d.1 ≤ N.lift f.operation}
  {φ : (V.cutBundle c.1 c.2).algebra ⟶ (W.cutBundle d.1 d.2).algebra} {hφ : φ ≫ f.map = g.map}
  {x : I → (testScheme (V.cutBundle c.1 c.2).algebra ⟶ X)}
  {hN : ∀ i ∈ N.punctured, ∃ j : I, testHom (inv f.map) ≫ U.points i = paramTuple x φ.hom j}

/-- **The modification at a point**: it takes the point of the bundle of the part to that of the
whole. -/
theorem comp_off_hom {Z : Over (Spec (CommRingCat.of k))} (u : Z ⟶ (U.torsor N).tot)
    (p : Z ⟶ ((V.cutBundle c.1 c.2).torsor.pullback (offToBase x φ.hom)).tot)
    (hp : p ≫ (V.cutBundle c.1 c.2).torsor.pullbackFst (offToBase x φ.hom) =
      u ≫ (sourceMap g c N h₁).hom)
    (hp' : u ≫ (U.torsor N).proj = (p ≫ SchemeTorsor.proj _) ≫ bottomDomain f d c N φ x hN) :
    p ≫ (bottomModification f g d c N h₁ h₂ φ hφ x hN).off.hom = u ≫ (sourceMap f d N h₂).hom := by
  let T := (sourceMap g c N h₁).lift
    (MapOver.ofPullback (V.cutBundle c.1 c.2).torsor (offToBase x φ.hom))
    (bottomDomain f d c N φ x hN) (bottomDomain_toBase f g d c N φ hφ x hN)
  have h : p ≫ T.hom = u := (sourceMap g c N h₁).isPullback.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) (MapOver.lift_hom_fst _ _ _ _)).trans hp))
    ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·) T.isPullback.w).trans
      ((Category.assoc _ _ _).symm.trans hp'.symm)))
  exact (Category.assoc p T.hom _).symm.trans (congrArg (· ≫ _) h)

variable (h₃ : d'.1 ≤ N.lift f.operation)
  {C : ChainPoint.{u, u + 1} X G} {τ : ColourOperation.{u + 1}}
  {e : C.operation = ColourOperation.toFactorisation.obj τ} (y : CrossChain W ⟨τ, C, e⟩)
  {n n' m : ChainNode C.operation} (hn : n ≤ m) (hn' : n' ≤ m) (hm : m.support.Nonempty)
  (hd : d.1 ≤ y.operation.lift (ColourChain.node ⟨τ, C, e⟩ n))
  (hd' : d'.1 ≤ y.operation.lift (ColourChain.node ⟨τ, C, e⟩ n'))
  (hU : N.lift f.operation ≤ y.operation.lift (ColourChain.node ⟨τ, C, e⟩ m))
  {q : BunPoint.Hom (V.cutBundle c.1 c.2) (W.cutBundle d'.1 d'.2)}
  (hq : (sourceMap f d' N h₃).hom ≫ q.torsor.hom = (sourceMap g c N h₁).hom)
  {r : ChainMoves.Disc C n ⟶ (C.torsor n).tot} (hr : r ≫ (C.torsor n).proj = 𝟙 _)
  {r' : ChainMoves.Disc C n' ⟶ (C.torsor n').tot} (hr' : r' ≫ (C.torsor n').proj = 𝟙 _)

section Points

variable {Z : Over (Spec (CommRingCat.of k))} {z : Z ⟶ ChainMoves.Disc C m}
  {t t' : Z ⟶ (C.torsor m).tot} (ht : t ≫ (C.torsor m).proj = z) (ht' : t' ≫ (C.torsor m).proj = z)

include hq ht ht' in
/-- **The move at a point** of a disc of a chain between two points of its bundles that the
modification takes to each other. -/
theorem lift_act_of_off {b : Z ⟶ G}
    (p : Z ⟶ ((V.cutBundle c.1 c.2).torsor.pullback (offToBase x φ.hom)).tot)
    {s₀ : Z ⟶ (W.cutBundle d.1 d.2).torsor.tot}
    (hs₀ : t ≫ (discToCut y m (h₂.trans hU)).hom = s₀)
    (h : p ≫ (bottomModification f g d c N h₁ h₂ φ hφ x hN).off.hom =
      lift s₀ b ≫ (W.cutBundle d.1 d.2).torsor.act)
    {t₀ : Z ⟶ (W.cutBundle d'.1 d'.2).torsor.tot}
    (ht₀ : t' ≫ (discToCut y m (h₃.trans hU)).hom = t₀)
    (h' : p ≫ (V.cutBundle c.1 c.2).torsor.pullbackFst (offToBase x φ.hom) = t₀ ≫ q.torsor.hom) :
    lift t b ≫ (C.torsor m).act = t' := by
  have hdm : d.1 ≤ y.operation.lift (ColourChain.node ⟨τ, C, e⟩ m) := h₂.trans hU
  have hdm' : d'.1 ≤ y.operation.lift (ColourChain.node ⟨τ, C, e⟩ m) := h₃.trans hU
  -- the point of the bundle of the part
  let P := (V.cutBundle c.1 c.2).torsor
  let v := (p ≫ (P.pullback (offToBase x φ.hom)).proj) ≫ bottomDomain f d c N φ x hN
  let u : Z ⟶ (U.torsor N).tot := (sourceMap g c N h₁).isPullback.lift
    (p ≫ P.pullbackFst (offToBase x φ.hom)) v (by
      refine (Category.assoc _ _ _).trans
        ((congrArg (p ≫ ·) (P.isPullback_pullbackFst _).w).trans ?_)
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (_ ≫ ·) (bottomDomain_toBase f g d c N φ hφ x hN).symm)
  have hu₁ : u ≫ (sourceMap g c N h₁).hom = p ≫ P.pullbackFst (offToBase x φ.hom) :=
    IsPullback.lift_fst _ _ _ _
  have hu₂ : u ≫ (U.torsor N).proj = v := IsPullback.lift_snd _ _ _ _
  have hoff := comp_off_hom (h₁ := h₁) (h₂ := h₂) (hφ := hφ) u p hu₁.symm hu₂
  have hproj {D : GlobalCut W.operation} (h₀ : D.1 ≤ y.operation.lift
      (ColourChain.node ⟨τ, C, e⟩ m)) {w : Z ⟶ (C.torsor m).tot} (hw : w ≫ (C.torsor m).proj = z)
      {w' : Z ⟶ (W.cutBundle D.1 D.2).torsor.tot} (h : w ≫ (discToCut y m h₀).hom = w') :
      w' ≫ (W.cutBundle D.1 D.2).torsor.proj =
        z ≫ (y.restriction m).base ≫ graphsComplementι _ :=
    (congrArg (· ≫ _) h).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (w ≫ ·) (discToCut y m h₀).isPullback.w).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hw))))
  have hs : s₀ ≫ (W.cutBundle d.1 d.2).torsor.proj = _ := hproj hdm ht hs₀
  have ht₁ : t₀ ≫ (W.cutBundle d'.1 d'.2).torsor.proj = _ := hproj hdm' ht' ht₀
  have hp : (p ≫ (P.pullback (offToBase x φ.hom)).proj) ≫ graphsComplementι (paramTuple x φ.hom) =
      z ≫ (y.restriction m).base ≫ graphsComplementι _ := by
    refine (Category.assoc _ _ _).trans ((congrArg (p ≫ ·)
      (bottomModification f g d c N h₁ h₂ φ hφ x hN).off.isPullback.w.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)))
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (W.cutBundle d.1 d.2).torsor.act_proj).trans ?_)
    exact (lift_fst_assoc _ _ _).trans hs
  have hu : u ≫ (sourceMap f d' N h₃).hom = t₀ := by
    refine q.torsor.isPullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) hq).trans (hu₁.trans h'))
    · refine (Category.assoc _ _ _).trans ((congrArg (u ≫ ·)
        (sourceMap f d' N h₃).isPullback.w).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hu₂).trans ?_)))
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (bottomDomain_sourceBase f d c N φ x hN)).trans (hp.trans ht₁.symm))
  have hcut (w : Z ⟶ (C.torsor m).tot) {D : GlobalCut W.operation}
      (h₀ : D.1 ≤ N.lift f.operation) (h : D.1 ≤ y.operation.lift (ColourChain.node ⟨τ, C, e⟩ m)) :
      ((w ≫ (y.restriction m).torsor.hom) ≫ (W.restrict hU).hom) ≫ (nodeToCut h₀).hom =
        w ≫ (discToCut y m h).hom := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (restrict_nodeToCut h₀ hU)).trans ?_)
    exact Category.assoc _ _ _
  have hmid : ((t' ≫ (y.restriction m).torsor.hom) ≫ (W.restrict hU).hom) ≫ (nodeToCut h₃).hom =
      (u ≫ (f.torsor N).hom) ≫ (nodeToCut (d := d') h₃).hom := by
    refine (hcut t' h₃ hdm').trans (ht₀.trans (hu.symm.trans ?_))
    exact (congrArg (u ≫ ·) (sourceMap_eq f d' N h₃)).trans (Category.assoc _ _ _).symm
  have key : (t' ≫ (y.restriction m).torsor.hom) ≫ (W.restrict hU).hom = u ≫ (f.torsor N).hom := by
    refine (nodeToCut (d := d') h₃).isPullback.hom_ext hmid (graphsComplement.hom_ext ?_)
    have h₈ := congrArg (· ≫ (cutWhole W d').proj) hmid
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (nodeToCut (d := d') h₃).isPullback.w.symm).trans ((Category.assoc _ _ _).symm.trans
        (h₈.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (nodeToCut (d := d') h₃).isPullback.w).trans (Category.assoc _ _ _).symm)))))
  refine (discToCut y m hdm).isPullback.hom_ext ?_ ?_
  · refine (lift_act_mapOver (discToCut y m hdm) t b).symm.trans ((congrArg
      (fun w => lift w b ≫ (W.cutBundle d.1 d.2).torsor.act) hs₀).trans (h.symm.trans
        (hoff.trans ?_)))
    refine (congrArg (u ≫ ·) (sourceMap_eq f d N h₂)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (nodeToCut (d := d) h₂).hom) key).symm.trans (hcut t' h₂ hdm)))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (C.torsor m).act_proj).trans ?_)
    exact (lift_fst_assoc _ _ _).trans (ht.trans ht'.symm)

end Points

include hq hU hm in
/-- **The move on the disc** of a chain between two sections that the modification takes to each
other. -/
theorem isMove_of_off {b : ChainMoves.Disc C m ⟶ G}
    (p : ChainMoves.Disc C m ⟶ ((V.cutBundle c.1 c.2).torsor.pullback (offToBase x φ.hom)).tot)
    {s₀ : ChainMoves.Disc C m ⟶ (W.cutBundle d.1 d.2).torsor.tot}
    (hs₀ : ChainMoves.discMap hn ≫ r ≫ (discToCut y n hd).hom = s₀)
    (h : p ≫ (bottomModification f g d c N h₁ h₂ φ hφ x hN).off.hom =
      lift s₀ b ≫ (W.cutBundle d.1 d.2).torsor.act)
    {t₀ : ChainMoves.Disc C m ⟶ (W.cutBundle d'.1 d'.2).torsor.tot}
    (ht₀ : ChainMoves.discMap hn' ≫ r' ≫ (discToCut y n' hd').hom = t₀)
    (h' : p ≫ (V.cutBundle c.1 c.2).torsor.pullbackFst (offToBase x φ.hom) = t₀ ≫ q.torsor.hom) :
    ChainMoves.IsMove hn hn' hr hr' b :=
  lift_act_of_off h₃ y hU hq (ChainMoves.sectionAt_proj hn r hr)
    (ChainMoves.sectionAt_proj hn' r' hr') p
    ((Category.assoc _ _ _).symm.trans ((sectionAt_nodeToCut y hd hr hn hm _).trans hs₀)) h
    ((Category.assoc _ _ _).symm.trans ((sectionAt_nodeToCut y hd' hr' hn' hm _).trans ht₀)) h'

end SatakeTheory.MainEquivalence

end
