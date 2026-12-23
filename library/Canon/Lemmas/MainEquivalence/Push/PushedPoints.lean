import Canon.Lemmas.MainEquivalence.Push.TypeMaps

/-!
# Points of a push

The push of a bundle along a section of a line maps a point of the bundle and a frame of the line to
a point of the push, over the same map of the types. If the contraction is trivial, translates of
the point by `b` and of the frame by `u` go to the translate by `b λ (u)`.

## Main definitions

* `MainEquivalence.TypePush.point`, `MainEquivalence.TypePush.Push.point`: the images.

## Main results

* `MainEquivalence.TypePush.Push.point_toType`: the image in the type.
* `MainEquivalence.PushMap.lift_act_hom`, `MainEquivalence.TypePush.Push.point_act`: translates.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard
open scoped MonObj

/-- Maps to a pullback compose. -/
theorem CategoryTheory.IsPullback.comp_lift {C : Type*} [Category* C] {P X Y Z W W' : C} {a : P ⟶ X}
    {b : P ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z} (s : IsPullback a b p q) {f : W' ⟶ W} {x : W ⟶ X}
    {y : W ⟶ Y} {x' : W' ⟶ X} {y' : W' ⟶ Y} (w : x ≫ p = y ≫ q) (w' : x' ≫ p = y' ≫ q)
    (hx : f ≫ x = x') (hy : f ≫ y = y') : f ≫ s.lift x y w = s.lift x' y' w' :=
  s.hom_ext (by rw [Category.assoc, s.lift_fst, s.lift_fst, hx])
    (by rw [Category.assoc, s.lift_snd, s.lift_snd, hy])

/-- The action on an inverse image, on points. -/
theorem AlgebraicGeometry.SchemeTorsor.lift_act_pullback {B : Scheme.{u}} {G Y Y' V : Over B}
    [GrpObj G] (T : SchemeTorsor G Y) (f : Y' ⟶ Y) {x x' : V ⟶ T.tot} {z z' : V ⟶ Y'} {g : V ⟶ G}
    (hx : x' = lift x g ≫ T.act) (hz : z' = z) (w : x ≫ T.proj = z ≫ f)
    (w' : x' ≫ T.proj = z' ≫ f) : (T.isPullback_pullbackFst f).lift x' z' w' =
      lift ((T.isPullback_pullbackFst f).lift x z w) g ≫ (T.pullback f).act := by
  refine (T.isPullback_pullbackFst f).hom_ext ?_ ?_
  · rw [IsPullback.lift_fst, hx, Category.assoc, T.act_pullbackFst, comp_lift_assoc, lift_fst_assoc,
      IsPullback.lift_fst, lift_snd]
  · rw [IsPullback.lift_snd, hz, Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc,
      IsPullback.lift_snd]

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X P M Y Y₀ W W' : Over (Spec (CommRingCat.of k))} [GrpObj P]
  {c : Contraction P}

/-- **A central push on points.** -/
theorem PushMap.lift_act_hom (hc : c.act = snd _ _) {L : SchemeTorsor (lineUnits k) Y}
    {s : SectionOfLine L} {E : SchemeTorsor P Y} {q : Y ⟶ Y₀} {F : SchemeTorsor P Y₀}
    (h : PushMap c s E q F) {x x' : W ⟶ E.tot} {y y' : W ⟶ L.tot} {g : W ⟶ P} {u : W ⟶ lineUnits k}
    (hx : x' = lift x g ≫ E.act) (hy : y' = lift y u ≫ L.act) (w : x ≫ E.proj = y ≫ L.proj)
    (w' : x' ≫ E.proj = y' ≫ L.proj) : (E.isPullback_prodFst L).lift x' y' w' ≫ h.hom =
      lift ((E.isPullback_prodFst L).lift x y w ≫ h.hom) (g * (u ≫ c.cocharacter)) ≫ F.act := by
  have e : (E.isPullback_prodFst L).lift x' y' w' =
      lift ((E.isPullback_prodFst L).lift x y w) (lift g u) ≫ (E.prod L).act := by
    refine (E.isPullback_prodFst L).hom_ext ?_ ?_
    · rw [IsPullback.lift_fst, hx, Category.assoc, SchemeTorsor.act_prodFst, comp_lift_assoc,
        lift_fst_assoc, IsPullback.lift_fst, lift_snd_assoc, lift_fst]
    · rw [IsPullback.lift_snd, hy, Category.assoc, SchemeTorsor.act_prodSnd, comp_lift_assoc,
        lift_fst_assoc, IsPullback.lift_snd, lift_snd_assoc, lift_snd]
  rw [e, Category.assoc, h.act_hom, comp_lift_assoc, lift_fst_assoc]
  refine congrArg (lift _ · ≫ F.act)
    ((congrArg (_ ≫ ·) (pushCocycle_eq_centralMul hc s E)).trans ?_)
  rw [lift_snd_assoc, SchemeTorsor.lift_centralMul]

variable [GrpObj M]

/-- The image of a pair of a point of a torsor and a point of a line. -/
theorem lift_comp_comp_eq {Z Z₀ : Over (Spec (CommRingCat.of k))} {E : SchemeTorsor P Y}
    {T : SchemeTorsor M Y₀} {L : SchemeTorsor (lineUnits k) Y₀} {f : Y ⟶ Y₀} {t : E.tot ⟶ T.tot}
    {r : (E.prod (L.pullback f)).tot ⟶ (T.prod L).tot} (hr₁ : r ≫ T.prodFst L = E.prodFst _ ≫ t)
    (hr₂ : r ≫ T.prodSnd L = E.prodSnd _ ≫ L.pullbackFst f)
    {p : (E.prod (L.pullback f)).tot ⟶ Z} {e₀ : Z ⟶ Z₀} {w : (T.prod L).tot ⟶ Z₀}
    (hp : p ≫ e₀ = r ≫ w) {e : W ⟶ E.tot} {l : W ⟶ L.tot} {y : W ⟶ Y} (hl : l ≫ L.proj = y ≫ f)
    (he : e ≫ E.proj = (L.isPullback_pullbackFst f).lift l y hl ≫ (L.pullback f).proj)
    (h : (e ≫ t) ≫ T.proj = l ≫ L.proj) :
    ((E.isPullback_prodFst (L.pullback f)).lift e _ he ≫ p) ≫ e₀ =
      (T.isPullback_prodFst L).lift (e ≫ t) l h ≫ w := by
  rw [Category.assoc, hp, ← Category.assoc]
  refine congrArg (· ≫ w) ((T.isPullback_prodFst L).hom_ext ?_ ?_)
  · rw [Category.assoc, hr₁, IsPullback.lift_fst_assoc, IsPullback.lift_fst]
  · rw [Category.assoc, hr₂, IsPullback.lift_snd_assoc, IsPullback.lift_fst, IsPullback.lift_snd]

variable {V V₀ : BunPoint X M} {c' : Contraction M}

namespace TypePush

section Types

variable (t : TypePush c' V V₀) {x : W ⟶ V.torsor.tot} {l : W ⟶ t.line.tot}
  (h : x ≫ V.torsor.proj = l ≫ t.line.proj)

variable (x l) in
/-- The image of a point of the type and a frame of the line. -/
def point : W ⟶ V₀.torsor.tot :=
  (V.torsor.isPullback_prodFst t.line).lift x l h ≫ t.map.hom

theorem comp_point (f : W' ⟶ W) (h' : (f ≫ x) ≫ V.torsor.proj = (f ≫ l) ≫ t.line.proj) :
    f ≫ t.point x l h = t.point (f ≫ x) (f ≫ l) h' :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t.map.hom)
    ((V.torsor.isPullback_prodFst t.line).comp_lift _ _ rfl rfl))

theorem point_proj : t.point x l h ≫ V₀.torsor.proj =
    l ≫ t.line.proj ≫ X ◁ (algSpec (.of k)).map t.base.op := by
  rw [point, Category.assoc, t.map.hom_proj, SchemeTorsor.prod_proj,
    (V.torsor.isPullback_prodFst t.line).w, Category.assoc, IsPullback.lift_snd_assoc]

end Types

variable {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {E : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀}
  {t : TypePush c' V V₀} (p : t.Push c E E₀) {e : W ⟶ E.right.torsor.tot} {l : W ⟶ t.line.tot}
  (h : (e ≫ E.toType) ≫ V.torsor.proj = l ≫ t.line.proj)

variable (e l) in
/-- The image of a point of a bundle and a frame of the line. -/
def Push.point : W ⟶ E₀.right.torsor.tot :=
  (E.right.torsor.isPullback_prodFst _).lift e ((t.line.isPullback_pullbackFst _).lift l
    (e ≫ E.right.torsor.proj) (h.symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (e ≫ ·) E.toType_proj).trans (Category.assoc _ _ _).symm))))
    (IsPullback.lift_snd _ _ _ _).symm ≫ p.map.hom

/-- The image in the type. -/
theorem Push.point_toType : p.point e l h ≫ E₀.toType = t.point (e ≫ E.toType) l h :=
  lift_comp_comp_eq (pairMap_fst E) (pairMap_snd E) p.hom_toType _ _ h

theorem Push.point_proj : p.point e l h ≫ E₀.right.torsor.proj =
    e ≫ E.right.torsor.proj ≫ X ◁ (algSpec (.of k)).map p.base.op :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) p.map.hom_proj).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (IsPullback.lift_fst _ _ _ _)))).trans (Category.assoc _ _ _))))

theorem Push.comp_point (f : W' ⟶ W)
    (h' : ((f ≫ e) ≫ E.toType) ≫ V.torsor.proj = (f ≫ l) ≫ t.line.proj) :
    f ≫ p.point e l h = p.point (f ≫ e) (f ≫ l) h' :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p.map.hom)
    ((E.right.torsor.isPullback_prodFst _).comp_lift _ _ rfl
      ((t.line.isPullback_pullbackFst _).comp_lift _ _ rfl (Category.assoc _ _ _).symm)))

/-- **Translates** of a point of a bundle and a frame of the line. -/
theorem Push.point_act (hc : c.act = snd _ _) {e' : W ⟶ E.right.torsor.tot} {l' : W ⟶ t.line.tot}
    {b : W ⟶ P} {u : W ⟶ lineUnits k} (he : e' = lift e b ≫ E.right.torsor.act)
    (hl : l' = lift l u ≫ t.line.act)
    (h' : (e' ≫ E.toType) ≫ V.torsor.proj = l' ≫ t.line.proj) : p.point e' l' h' =
      lift (p.point e l h) (b * (u ≫ c.cocharacter)) ≫ E₀.right.torsor.act := by
  refine PushMap.lift_act_hom hc p.map he (t.line.lift_act_pullback _ hl ?_ _ _) _ _
  rw [he, Category.assoc, SchemeTorsor.act_proj, lift_fst_assoc]

end TypePush

end MainEquivalence
