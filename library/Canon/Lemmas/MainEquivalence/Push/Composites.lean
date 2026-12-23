import Canon.Lemmas.MainEquivalence.Covectors.Isomorphisms
import Canon.Lemmas.MainEquivalence.Push.PairAtlas
import Canon.Lemmas.MainEquivalence.Push.PushPrestack

/-!
# Composites of pushes

Let the cocharacters `λ` and `ν` contract a group. If `F` is the push of a bundle `E` for `λ`, along
a section of a line, and `F₁` is that of `F` for `ν`, along the same section, then `F₁` is the push
of `E` for `λ + ν`. All pushes for `λ + ν` are composites of this kind.

## Main definitions

* `MainEquivalence.Contraction.IsComposite`: composites of contractions.
* `MainEquivalence.PushMap.trans`, `MainEquivalence.TypePush.trans`,
  `MainEquivalence.TypePush.Push.trans`: composites of pushes.

## Main result

* `MainEquivalence.TypePush.Push.existsUnique_trans`: pushes for a composite.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands
open DerivedGeometry.ClassicalPrestack (isIso_of_isIso_map)
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [CommRing k] {P : Over (Spec (CommRingCat.of k))} [GrpObj P]

/-- The contraction `c₁` is `c` followed by `c₀`, and `c₀` does not move the cocharacter of `c`. -/
structure Contraction.IsComposite (c₁ c c₀ : Contraction P) : Prop where
  cocharacter_eq : c₁.cocharacter = c.cocharacter * c₀.cocharacter
  act_eq {V : Over (Spec (CommRingCat.of k))} (a : V ⟶ lineMonoid k) (p : V ⟶ P) :
    lift a p ≫ c₁.act = lift a (lift a p ≫ c.act) ≫ c₀.act
  act_cocharacter {V : Over (Spec (CommRingCat.of k))} (a : V ⟶ lineMonoid k)
    (u : V ⟶ lineUnits k) : lift a (u ≫ c.cocharacter) ≫ c₀.act = u ≫ c.cocharacter

/-- Trivial actions under composites. -/
theorem Contraction.IsComposite.of_isCompatible {M : Over (Spec (CommRingCat.of k))} [GrpObj M]
    {π : P ⟶ M} [IsMonHom π] {c₁ c c₀ : Contraction P} {c₁' c' c₀' : Contraction M}
    (h : c₁.IsComposite c c₀) (hc₁ : c₁.IsCompatible c₁' π) (hc : c.IsCompatible c' π)
    (hc₀ : c₀.IsCompatible c₀' π) (h₁ : c₁'.act = snd _ _) (h' : c'.act = snd _ _)
    (h₀ : c₀'.act = snd _ _) : c₁'.IsComposite c' c₀' where
  cocharacter_eq := by
    rw [← hc₁.cocharacter_comp, ← hc.cocharacter_comp, ← hc₀.cocharacter_comp, h.cocharacter_eq,
      MonObj.mul_comp]
  act_eq a p := by rw [h₁, h', h₀, lift_snd, lift_snd]
  act_cocharacter a u := by rw [h₀, lift_snd]

section Torsors

variable {c₁ c c₀ : Contraction P} {Y Y₀ Y₁ : Over (Spec (CommRingCat.of k))}
  {L : SchemeTorsor (lineUnits k) Y} {L₀ : SchemeTorsor (lineUnits k) Y₀} {s : SectionOfLine L}
  {s₀ : SectionOfLine L₀} {E : SchemeTorsor P Y} {q : Y ⟶ Y₀} {F : SchemeTorsor P Y₀}
  {q₀ : Y₀ ⟶ Y₁} {F₁ : SchemeTorsor P Y₁}

/-- The pair of the image of `(x, l)` in the push and of `l`. -/
def PushMap.toPairs (m : PushMap c s E q F) (l : MapOver q L L₀) :
    (E.prod L).tot ⟶ (F.prod L₀).tot :=
  (F.isPullback_prodFst L₀).lift m.hom (E.prodSnd L ≫ l.hom) (by
    rw [m.hom_proj, Category.assoc, l.isPullback.w, SchemeTorsor.prod_proj, Category.assoc,
      ← reassoc_of% (E.isPullback_prodFst L).w])

@[reassoc]
theorem PushMap.toPairs_fst (m : PushMap c s E q F) (l : MapOver q L L₀) :
    m.toPairs l ≫ F.prodFst L₀ = m.hom :=
  (F.isPullback_prodFst L₀).lift_fst _ _ _

@[reassoc]
theorem PushMap.toPairs_snd (m : PushMap c s E q F) (l : MapOver q L L₀) :
    m.toPairs l ≫ F.prodSnd L₀ = E.prodSnd L ≫ l.hom :=
  (F.isPullback_prodFst L₀).lift_snd _ _ _

theorem PushMap.comp_toPairs_snd (m : PushMap c s E q F) (l : MapOver q L L₀)
    (hl : l.hom ≫ s₀.toFun = s.toFun) {T : Over (Spec (CommRingCat.of k))}
    (x : T ⟶ (E.prod L).tot) :
    (x ≫ m.toPairs l) ≫ F.prodSnd L₀ ≫ s₀.toFun = x ≫ E.prodSnd L ≫ s.toFun := by
  rw [Category.assoc, m.toPairs_snd_assoc, hl]

/-- Composites of pushes respect maps of torsors that both pushes respect. -/
theorem PushMap.toPairs_hom_comp_eq {M Z Z₀ S S₀ : Over (Spec (CommRingCat.of k))} [GrpObj M]
    {c' : Contraction M} {K : SchemeTorsor (lineUnits k) Z} {K₀ : SchemeTorsor (lineUnits k) Z₀}
    {s' : SectionOfLine K} {T : SchemeTorsor M Z} {T₀ : SchemeTorsor M Z₀} {q' : Z ⟶ Z₀}
    {m : PushMap c s E q F} {t : PushMap c' s' T q' T₀} {l : MapOver q L L₀} {l' : MapOver q' K K₀}
    {r : (E.prod L).tot ⟶ (T.prod K).tot} {r₀ : (F.prod L₀).tot ⟶ (T₀.prod K₀).tot}
    {e₀ : F.tot ⟶ T₀.tot} {a : L.tot ⟶ K.tot} {a₀ : L₀.tot ⟶ K₀.tot}
    (hr₀ : r₀ ≫ T₀.prodFst K₀ = F.prodFst L₀ ≫ e₀) (hr₀' : r₀ ≫ T₀.prodSnd K₀ = F.prodSnd L₀ ≫ a₀)
    (hr : r ≫ T.prodSnd K = E.prodSnd L ≫ a) (h : m.hom ≫ e₀ = r ≫ t.hom)
    (h' : l.hom ≫ a₀ = a ≫ l'.hom) {m₀ : (F.prod L₀).tot ⟶ S} {e₁ : S ⟶ S₀}
    {w₀ : (T₀.prod K₀).tot ⟶ S₀} (h₀ : m₀ ≫ e₁ = r₀ ≫ w₀) :
    (m.toPairs l ≫ m₀) ≫ e₁ = r ≫ t.toPairs l' ≫ w₀ := by
  rw [Category.assoc, h₀, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ w₀) ((T₀.isPullback_prodFst K₀).hom_ext ?_ ?_)
  · rw [Category.assoc, hr₀, m.toPairs_fst_assoc, Category.assoc, t.toPairs_fst, h]
  · rw [Category.assoc, hr₀', m.toPairs_snd_assoc, Category.assoc, t.toPairs_snd, reassoc_of% hr,
      h']

theorem PushMap.act_toPairs (m : PushMap c s E q F) (l : MapOver q L L₀) :
    (E.prod L).act ≫ m.toPairs l = lift (fst _ _ ≫ m.toPairs l)
      (lift (pushCocycle c s E) (snd _ _ ≫ snd _ _)) ≫ (F.prod L₀).act := by
  apply (F.isPullback_prodFst L₀).hom_ext
  · rw [Category.assoc, m.toPairs_fst, m.act_hom, Category.assoc, SchemeTorsor.act_prodFst,
      comp_lift_assoc]
    simp [m.toPairs_fst]
  · rw [Category.assoc, m.toPairs_snd, SchemeTorsor.act_prodSnd_assoc, l.act_hom, Category.assoc,
      SchemeTorsor.act_prodSnd, comp_lift_assoc, comp_lift_assoc]
    simp [m.toPairs_snd]

/-- **Composites of pushes.** -/
def PushMap.trans (m : PushMap c s E q F) (h : c₁.IsComposite c c₀) (l : MapOver q L L₀)
    (hl : l.hom ≫ s₀.toFun = s.toFun) (m₀ : PushMap c₀ s₀ F q₀ F₁) {q₁ : Y ⟶ Y₁}
    (hq : q ≫ q₀ = q₁) : PushMap c₁ s E q₁ F₁ where
  hom := m.toPairs l ≫ m₀.hom
  hom_proj := by
    rw [Category.assoc, m₀.hom_proj, SchemeTorsor.prod_proj, Category.assoc, m.toPairs_fst_assoc,
      reassoc_of% m.hom_proj, hq]
  act_hom := by
    have e : lift (fst _ _ ≫ m.toPairs l) (lift (pushCocycle c s E) (snd _ _ ≫ snd _ _)) ≫
        pushCocycle c₀ s₀ F = pushCocycle c₁ s E := by
      have h₁ := h.act_cocharacter (fst (E.prod L).tot (P ⊗ lineUnits k) ≫ E.prodSnd L ≫ s.toFun)
        (snd _ _ ≫ snd _ _)
      rw [Category.assoc] at h₁
      rw [lift_pushCocycle, Category.assoc, m.toPairs_snd_assoc, hl]
      conv_lhs => rw [pushCocycle]
      rw [c₀.isHomFamily, h₁, ← h.act_eq, pushCocycle, h.cocharacter_eq, mul_assoc, Category.assoc,
        MonObj.comp_mul, MonObj.comp_mul]
    rw [← Category.assoc, m.act_toPairs, Category.assoc, m₀.act_hom, comp_lift_assoc, e]
    simp
end Torsors

namespace TypePush

variable {X M : Over (Spec (CommRingCat.of k))} [GrpObj M] {π : P ⟶ M} [IsMonHom π]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {c₁ c c₀ : Contraction P}
  {c₁' c' c₀' : Contraction M} {V V₀ V₁ : BunPoint X M} (t : TypePush c' V V₀)

/-- **Composites of pushes of types.** -/
def trans (h : c₁'.IsComposite c' c₀') (t₀ : TypePush c₀' V₀ V₁)
    (l : MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line)
    (hl : l.hom ≫ t₀.sec.toFun = t.sec.toFun) : TypePush c₁' V V₁ where
  line := t.line
  sec := t.sec
  base := t₀.base ≫ t.base
  map := t.map.trans h l hl t₀.map (whiskerLeft_algSpec_comp X _ _)

variable {t} {h' : c₁'.IsComposite c' c₀'} {t₀ : TypePush c₀' V₀ V₁}
    {l : MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line}
    {hl : l.hom ≫ t₀.sec.toFun = t.sec.toFun}

theorem Push.whiskerLeft_comp {E : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀}
    (p : t.Push c E E₀) :
    X ◁ (algSpec (.of k)).map p.base.op ≫ X ◁ (algSpec (.of k)).map E₀.hom.map.op =
      X ◁ (algSpec (.of k)).map E.hom.map.op ≫ X ◁ (algSpec (.of k)).map t.base.op := by
  have h := whiskerLeft_algSpec_comp X E₀.hom.map p.base
  rw [p.map_comp_base] at h
  exact h.trans (whiskerLeft_algSpec_comp X t.base E.hom.map).symm

theorem Push.restrict_hom_toFun {E : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀}
    (p : t.Push c E E₀) (h : l.hom ≫ t₀.sec.toFun = t.sec.toFun) :
    (l.restrict _ p.whiskerLeft_comp).hom ≫
      (t₀.sec.pullback (X ◁ (algSpec (.of k)).map E₀.hom.map.op)).toFun =
        (t.sec.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)).toFun :=
  (l.restrict_hom_fst_assoc _ p.whiskerLeft_comp _).trans (congrArg (_ ≫ ·) h)

/-- **Composites of pushes of bundles.** -/
def Push.trans {E : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀} {E₁ : BundlesOfType X π V₁}
    (p : t.Push c E E₀) (h : c₁.IsComposite c c₀) (p₀ : t₀.Push c₀ E₀ E₁) :
    (t.trans h' t₀ l hl).Push c₁ E E₁ where
  base := p₀.base ≫ p.base
  map_comp_base := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p.base) p₀.map_comp_base).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (t₀.base ≫ ·) p.map_comp_base).trans
      (Category.assoc _ _ _).symm)
  map := p.map.trans h (l.restrict _ p.whiskerLeft_comp) (p.restrict_hom_toFun hl) p₀.map
    (whiskerLeft_algSpec_comp X _ _)
  hom_toType := PushMap.toPairs_hom_comp_eq (pairMap_fst E₀) (pairMap_snd E₀) (pairMap_snd E)
    p.hom_toType (l.restrict_hom_fst _ p.whiskerLeft_comp) p₀.hom_toType

theorem Push.trans_precomp {E : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀}
    {E₁ E₂ : BundlesOfType X π V₁} (p : t.Push c E E₀) (h : c₁.IsComposite c c₀)
    (p₀ : t₀.Push c₀ E₀ E₂) (n : E₁ ⟶ E₂) :
    p.trans (h' := h') (hl := hl) h (p₀.precomp n) = (p.trans h p₀).precomp n :=
  Push.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm

variable [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]

/-- **Each push for a composite is a composite of pushes**, in one way only. -/
theorem Push.existsUnique_trans {E : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀}
    {E₁ : BundlesOfType X π V₁} (p : t.Push c E E₀) [IsIso p.base] (h : c₁.IsComposite c c₀)
    (hc₀ : c₀.IsCompatible c₀' π) (hc₁ : c₁.IsCompatible c₁' π)
    (p₁ : (t.trans h' t₀ l hl).Push c₁ E E₁) : ∃! p₀ : t₀.Push c₀ E₀ E₁, p.trans h p₀ = p₁ := by
  obtain ⟨E₂, q, hq, hqu⟩ := t₀.exists_universal hc₀ E₀
  obtain ⟨E₃, q', hq', hqu'⟩ := (t.trans h' t₀ l hl).exists_universal hc₁ E
  obtain ⟨m, hm, -⟩ := hqu' (p.trans h q)
  have hm' : m.right.map ≫ q'.base = q.base ≫ p.base := congrArg Push.base hm
  have : IsIso (m.right.map ≫ q'.base) := hm' ▸ inferInstance
  have : IsIso ((bundlesOfType X π V₁).p.map m) := IsIso.of_isIso_comp_right m.right.map q'.base
  have : IsIso m := isIso_of_isIso_map (X := bundlesOfType X π V₁) m
  obtain ⟨m₁, hm₁, hu⟩ := hqu' p₁
  have key (n : E₁ ⟶ E₂) : p.trans h (q.precomp n) = p₁ ↔ n ≫ m = m₁ := by
    rw [trans_precomp, ← hm, ← precomp_comp]
    exact ⟨hu _, fun e => e ▸ hm₁⟩
  refine ⟨q.precomp (m₁ ≫ inv m), (key _).2 (by simp), fun p₀ hp₀ => ?_⟩
  obtain ⟨n, rfl, -⟩ := hqu p₀
  rw [← (key n).1 hp₀, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end TypePush

end MainEquivalence
