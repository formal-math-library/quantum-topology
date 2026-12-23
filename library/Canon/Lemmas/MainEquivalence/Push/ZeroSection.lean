import Canon.Lemmas.CategoryTheory.CompHEq
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.PulledBackMaps
import Canon.Lemmas.MainEquivalence.Reducible.UniversalScaling
import Canon.MainEquivalence.ConstantType
import Canon.MainEquivalence.TypeTower

/-!
# Pushes along the section zero

Let a cocharacter contract `B` to its centraliser `B'`, for instance a Borel subgroup to that of a
Levi subgroup. The push of a bundle for `B` along the section zero of a line is induced from the
push of the bundle for `B'` under it. So the functions on the bundles for `B` of a given type that
are inverse images along this push come from the bundles for `B'`.

## Main results

* `MainEquivalence.TypePush.IsPullbackFunction.apply_tower_of_zero`: the function of a bundle for
  `B` is that of the bundle for `B'` under it.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open LanglandsTheory.BunPicard LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

section Zero

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

theorem comp_lineFunction_zero {A C : CommAlgCat.{u} k}
    (w : (algSpec (.of k)).obj (op C) ⟶ (algSpec (.of k)).obj (op A)) :
    w ≫ lineFunction (0 : A) = lineFunction 0 := by
  obtain ⟨g, rfl⟩ := algHomEquivSpec.surjective w
  exact (map_comp_lineFunction (CommAlgCat.ofHom g) 0).trans (congrArg _ (map_zero g))

/-- The section zero at affine points. -/
theorem comp_toFun_of_smul_zero {ℓ : BunPoint X (lineUnits k)} {x : SectionOfLine ℓ.torsor}
    (hx : (x.smul 0).toFun = x.toFun) {A : CommAlgCat.{u} k}
    (w : (algSpec (.of k)).obj (op A) ⟶ ℓ.torsor.tot) : w ≫ x.toFun = lineFunction 0 := by
  have h : x.toFun = ℓ.torsor.proj ≫ snd _ _ ≫ lineFunction 0 :=
    hx.symm.trans (lineFunction_zero_mul _ _)
  rw [h, ← comp_lineFunction_zero (w ≫ ℓ.torsor.proj ≫ snd _ _)]
  simp

/-- At the section zero the cocycle of the push comes from the centraliser of the cocharacter. -/
theorem pushCocycle_comp_of_zero {B B' : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj B']
    {ρ : B ⟶ B'} {c : Contraction B} {c₀ : Contraction B'} {s : B' ⟶ B} [IsMonHom s]
    (hcs : c₀.IsCompatible c s)
    (hzero : ∀ {A : CommAlgCat.{u} k} (p : (algSpec (.of k)).obj (op A) ⟶ B),
      lift (lineFunction (0 : A)) p ≫ c.act = p ≫ ρ ≫ s) (hs : s ≫ ρ = 𝟙 B')
    {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y} {E : SchemeTorsor B Y'}
    {F : SchemeTorsor B' Y} {e : E.tot ⟶ F.tot} {L : SchemeTorsor (lineUnits k) Y}
    {L' : SchemeTorsor (lineUnits k) Y'} (he : e ≫ F.proj = E.proj ≫ f) (l : MapOver f L' L)
    {x : SectionOfLine L} {x' : SectionOfLine L'} (hl : l.hom ≫ x.toFun = x'.toFun)
    (hx : ∀ {A : CommAlgCat.{u} k} (p : (algSpec (.of k)).obj (op A) ⟶ L.tot),
      p ≫ x.toFun = lineFunction 0) :
    (pairs he l ⊗ₘ ρ ▷ lineUnits k) ≫ pushCocycle c₀ x F ≫ s = pushCocycle c x' E := by
  refine hom_ext_affinePoints fun R _ _ w => ?_
  let w' : (algSpec (.of k)).obj (op (.of k R)) ⟶ _ := w
  change w' ≫ _ = w' ≫ _
  obtain ⟨y, p, u, hw⟩ : ∃ (y : _ ⟶ (E.prod L').tot) (p : _ ⟶ B) (u : _ ⟶ lineUnits k),
      lift y (lift p u) = w' :=
    ⟨w' ≫ fst _ _, w' ≫ snd _ _ ≫ fst _ _, w' ≫ snd _ _ ≫ snd _ _, by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp⟩
  have h₁ : lift y (lift p u) ≫ (pairs he l ⊗ₘ ρ ▷ lineUnits k) =
      lift (y ≫ pairs he l) (lift (p ≫ ρ) u) := by
    simp
  have h₂ : (y ≫ pairs he l) ≫ F.prodSnd L ≫ x.toFun = lineFunction 0 := by
    rw [← hx (y ≫ pairs he l ≫ F.prodSnd L)]
    simp
  have h₃ : y ≫ E.prodSnd L' ≫ x'.toFun = lineFunction 0 := by
    rw [← hl, ← hx (y ≫ E.prodSnd L' ≫ l.hom)]
    simp
  rw [← hw, reassoc_of% h₁, ← Category.assoc, lift_pushCocycle, lift_pushCocycle, h₂, h₃, hzero,
    MonObj.mul_comp, Category.assoc, Category.assoc, hcs.cocharacter_comp, hcs.act_comp,
    lift_whiskerLeft_assoc, hzero, Category.assoc, Category.assoc, reassoc_of% hs]

/-- **The push along the section zero** is induced from the centraliser of the cocharacter. -/
theorem exists_pushMap_of_zero {B B' : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj B']
    [IsAffineHom B.hom] [Flat B.hom] [LocallyOfFinitePresentation B.hom]
    {ρ : B ⟶ B'} [IsMonHom ρ] {c : Contraction B} {c₀ : Contraction B'} {s : B' ⟶ B} [IsMonHom s]
    (hcs : c₀.IsCompatible c s)
    (hzero : ∀ {A : CommAlgCat.{u} k} (p : (algSpec (.of k)).obj (op A) ⟶ B),
      lift (lineFunction (0 : A)) p ≫ c.act = p ≫ ρ ≫ s) (hs : s ≫ ρ = 𝟙 B')
    {Y Y' Y₀ : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y} {E : SchemeTorsor B Y'}
    {F : SchemeTorsor B' Y} {e : E.tot ⟶ F.tot} {L : SchemeTorsor (lineUnits k) Y}
    {L' : SchemeTorsor (lineUnits k) Y'} (he : e ≫ F.proj = E.proj ≫ f)
    (hact : E.act ≫ e = lift (fst _ _ ≫ e) (snd _ _ ≫ ρ) ≫ F.act) (l : MapOver f L' L)
    {x : SectionOfLine L} {x' : SectionOfLine L'} (hl : l.hom ≫ x.toFun = x'.toFun)
    (hx : ∀ {A : CommAlgCat.{u} k} (p : (algSpec (.of k)).obj (op A) ⟶ L.tot),
      p ≫ x.toFun = lineFunction 0) {q : Y ⟶ Y₀} {F₀ : SchemeTorsor B' Y₀}
    (m : PushMap c₀ x F q F₀) {q' : Y' ⟶ Y₀} (hq : f ≫ q = q') :
    ∃ r : PushMap c x' E q' (inducedAlong s F₀),
      r.hom = (pairs he l ≫ m.hom) ≫ toInducedAlong s F₀ := by
  let r := (m.precomp (pairs he l) (pairs_proj he l) (act_pairs he l hact) hq).induced s
  exact ⟨{ r with
    act_hom := r.act_hom.trans (congrArg
      (fun κ => lift (fst _ _ ≫ r.hom) κ ≫ (inducedAlong s F₀).act)
      ((Category.assoc _ _ _).trans (pushCocycle_comp_of_zero hcs @hzero hs he l hl @hx))) }, rfl⟩

end Zero

variable {k : Type u} [CommRing k] {X B B' T : Over (Spec (CommRingCat.of k))} [GrpObj B]
  [GrpObj B'] [GrpObj T] {ρ : B ⟶ B'} {τ : B' ⟶ T} {π : B ⟶ T} [IsMonHom τ] [IsMonHom π]
  [IsAffineHom T.hom] [Flat T.hom] [LocallyOfFinitePresentation T.hom] {V V₀ : BunPoint X T}

/-- The same push of a bundle, with an equal map to the type. -/
theorem TypePush.Push.exists_of_eq {c : Contraction B} {c' : Contraction T} {t : TypePush c' V V₀}
    {E : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀} (q : t.Push c E E₀)
    {m : V₀ ⟶ (inducedFunctor X π).obj E₀.right} (hm : m = E₀.hom) :
    ∃ q' : t.Push c E (StructuredArrow.mk m), q'.base = q.base := by
  subst hm
  exact ⟨q, rfl⟩

/-- A bundle for `B'` of type `V` gives one for `B` of this type. -/
theorem BundlesOfType.exists_section {s : B' ⟶ B} [IsMonHom s] [IsAffineHom B.hom] [Flat B.hom]
    [LocallyOfFinitePresentation B.hom] (h' : s ≫ π = τ) (E : BundlesOfType X τ V) :
    ∃ m : V ⟶ (inducedFunctor X π).obj ((inducedFunctor X s).obj E.right), m.map = E.hom.map ∧
      m ≫ (inducedSteps X h').app E.right = E.hom ∧ toInducedAlong s E.right.torsor ≫
        toInducedAlong π (inducedAlong s E.right.torsor) ≫ m.torsor.hom = E.toType := by
  let θ : (inducedFunctor X π).obj ((inducedFunctor X s).obj E.right) ⟶
    (inducedFunctor X τ).obj E.right := (inducedSteps X h').app E.right
  have hθ : θ.map = 𝟙 E.right.algebra := map_inducedSteps h' E.right
  have hi : IsIso θ :=
    have := (bunStack X T).isStronglyCocartesian θ
    have : IsIso ((bunStack X T).p.map θ) := (congrArg IsIso hθ).mpr (IsIso.id E.right.algebra)
    Functor.IsStronglyCocartesian.isIso_of_base_isIso (bunStack X T).p ((bunStack X T).p.map θ) θ
  have hm : (E.hom ≫ inv θ) ≫ θ = E.hom := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨E.hom ≫ inv θ, ?_, hm, ?_⟩
  · refine Eq.trans ?_ (congrArg BunPoint.Hom.map hm)
    exact (Category.comp_id _).symm.trans (congrArg ((E.hom ≫ inv θ).map ≫ ·) hθ.symm)
  · have h₁ : θ.torsor.hom ≫ (inv θ).torsor.hom = 𝟙 _ :=
      congrArg (fun m => (BunPoint.Hom.torsor m).hom) (IsIso.inv_hom_id θ)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (E.hom ≫ inv θ).torsor.hom)
      (toInducedAlong_inducedSteps h' E.right).symm).trans ?_)
    change (toInducedAlong τ E.right.torsor ≫ θ.torsor.hom) ≫ (inv θ).torsor.hom ≫
      E.hom.torsor.hom = toInducedAlong τ E.right.torsor ≫ E.hom.torsor.hom
    refine (Category.assoc _ _ _).trans (congrArg (toInducedAlong τ E.right.torsor ≫ ·) ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E.hom.torsor.hom) h₁).trans
      (Category.id_comp _))

variable [IsMonHom ρ] [IsAffineHom B'.hom] [Flat B'.hom] [LocallyOfFinitePresentation B'.hom]
  (h : ρ ≫ τ = π)

/-- Two commutative squares, one after the other. -/
private theorem eq_comp_of_eq_comp {C : Type*} [Category* C] {A A₁ A₂ B₁ B₂ B₃ D : C} {i : A ⟶ A₁}
    {s : A₁ ⟶ A₂} {j : A ⟶ B₁} {j' : B₁ ⟶ A₂} (h : i ≫ s = j ≫ j') {m : A₂ ⟶ B₃} {e : B₁ ⟶ B₂}
    {i' : B₂ ⟶ B₃} (h' : j' ≫ m = e ≫ i') {f : B₃ ⟶ D} {x : A ⟶ D} (hx : x = i ≫ (s ≫ m) ≫ f)
    {y : A ⟶ B₂} (hy : y = j ≫ e) {z : B₂ ⟶ D} (hz : z = i' ≫ f) : x = y ≫ z := by
  rw [hx, hy, hz, Category.assoc, reassoc_of% h, reassoc_of% h', Category.assoc]

omit [IsMonHom ρ] [IsMonHom τ] [IsAffineHom B'.hom] [Flat B'.hom]
  [LocallyOfFinitePresentation B'.hom] in
/-- The map to the type of a composite. -/
theorem BundlesOfType.toType_mk_comp {W W' : BunPoint X T} {Q : BunPoint X B} (a : V ⟶ W)
    (b : W ⟶ W') (c : W' ⟶ (inducedFunctor X π).obj Q) :
    BundlesOfType.toType (π := π) (StructuredArrow.mk (a ≫ b ≫ c)) =
      toInducedAlong π Q.torsor ≫ (c.torsor.hom ≫ b.torsor.hom) ≫ a.torsor.hom :=
  rfl

/-- The map to the type, in two steps. -/
theorem BundlesOfType.toType_tower (E : BundlesOfType X τ V) (E' : BundlesOfType X ρ E.right) :
    ((E.tower h).obj E').toType = E'.toType ≫ E.toType :=
  eq_comp_of_eq_comp (toInducedAlong_inducedSteps h E'.right)
    (toInducedAlong_inducedMapOver (π := τ) E'.hom.torsor)
    (toType_mk_comp E.hom ((inducedFunctor X τ).map E'.hom) ((inducedSteps X h).app E'.right))
    rfl rfl

variable [IsAffineHom B.hom] [Flat B.hom] [LocallyOfFinitePresentation B.hom]

/-- **At the section zero** the function of a bundle for `B` comes from the bundle for `B'` under
it, where `B'` is the centraliser of the cocharacter. -/
theorem TypePush.IsPullbackFunction.apply_tower_of_zero {c : Contraction B} {c₀ : Contraction B'}
    {c' : Contraction T} (hc₀ : c₀.IsCompatible c' τ) {s : B' ⟶ B} [IsMonHom s]
    (hs : s ≫ ρ = 𝟙 B') (h' : s ≫ π = τ) (hcs : c₀.IsCompatible c s)
    (hzero : ∀ {A : CommAlgCat.{u} k} (p : (algSpec (.of k)).obj (op A) ⟶ B),
      lift (lineFunction (0 : A)) p ≫ c.act = p ≫ ρ ≫ s) {t : TypePush c' V V₀}
    (ht : (t.sec.smul (v := ⟨V.algebra, t.line⟩) 0).toFun = t.sec.toFun)
    {ψ₀ : ∀ E : BundlesOfType X π V₀, E.right.algebra}
    {ψ₀' : ∀ E : BundlesOfType X τ V₀, E.right.algebra}
    (hψ₀ : ∀ (E : BundlesOfType X π V₀) (E' : BundlesOfType X s E.right),
      ψ₀' ((E.tower h').obj E') = E'.hom.map (ψ₀ E))
    {ψ : ∀ E : BundlesOfType X π V, E.right.algebra} (hψ : t.IsPullbackFunction c ψ ψ₀)
    {ψ' : ∀ E : BundlesOfType X τ V, E.right.algebra} (hψ' : t.IsPullbackFunction c₀ ψ' ψ₀')
    (E : BundlesOfType X τ V) (E' : BundlesOfType X ρ E.right) :
    ψ ((E.tower h).obj E') = E'.hom.map (ψ' E) := by
  obtain ⟨E₀, ⟨q⟩⟩ := TypePush.exists_push hc₀ t E
  obtain ⟨m, hm, hm', hm''⟩ := E₀.exists_section h'
  let F₀ : BundlesOfType X π V₀ := StructuredArrow.mk (Y := (inducedFunctor X s).obj E₀.right) m
  let I : BundlesOfType X s F₀.right := StructuredArrow.mk (𝟙 _)
  have hI : ((F₀.tower h').obj I).hom = E₀.hom := by
    refine Eq.trans ?_ hm'
    exact congrArg (m ≫ ·) ((congrArg (· ≫ (inducedSteps X h').app E₀.right)
      ((inducedFunctor X π).map_id _)).trans (Category.id_comp _))
  obtain ⟨q₀, hq₀⟩ := q.exists_of_eq hI
  have h₁ : ψ' E = q.base (ψ₀ F₀) := by
    refine (hψ' E _ q₀).trans ((congrArg q₀.base (hψ₀ F₀ I)).trans ?_)
    exact congrArg (fun f => f.hom (ψ₀ F₀)) hq₀
  have hmap : ((E.tower h).obj E').hom.map = E.hom.map ≫ E'.hom.map :=
    (congrArg (fun f => E.hom.map ≫ E'.hom.map ≫ f) (map_inducedSteps h E'.right)).trans
      (congrArg (E.hom.map ≫ ·) (Category.comp_id _))
  have hF : F₀.hom.map ≫ q.base ≫ E'.hom.map = t.base ≫ ((E.tower h).obj E').hom.map := by
    rw [hmap]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E'.hom.map)
      ((congrArg (· ≫ q.base) hm).trans q.map_comp_base)).trans (Category.assoc _ _ _))
  have hq : X ◁ (algSpec (.of k)).map E'.hom.map.op ≫ X ◁ (algSpec (.of k)).map E.hom.map.op =
      X ◁ (algSpec (.of k)).map ((E.tower h).obj E').hom.map.op := by
    rw [hmap]
    exact whiskerLeft_algSpec_comp X _ _
  obtain ⟨l, hl⟩ := t.line.exists_pullback_mapOver hq
  obtain ⟨r, hr⟩ := exists_pushMap_of_zero hcs @hzero hs E'.toType_proj E'.act_toType l
    (x := t.sec.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)) (x' := t.sec.pullback _)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t.sec.toFun) hl)) (fun w =>
      (Category.assoc _ _ _).symm.trans (comp_toFun_of_smul_zero (ℓ := ⟨V.algebra, t.line⟩) ht
        (w ≫ t.line.pullbackFst _))) q.map (whiskerLeft_algSpec_comp X _ _)
  have hE : (MainEquivalence.pairs E'.toType_proj l ≫ q.map.hom) ≫ E₀.toType =
      t.pairMap ((E.tower h).obj E') ≫ t.map.hom :=
    comp_eq_of_pairs_comp E'.toType_proj l q.hom_toType rfl (TypePush.pairMap_fst E)
      (TypePush.pairMap_snd E) (TypePush.pairMap_fst _) (TypePush.pairMap_snd _)
      (E.toType_tower h E').symm hl
  let p : t.Push c ((E.tower h).obj E') F₀ :=
    { base := q.base ≫ E'.hom.map
      map_comp_base := hF
      map := r
      hom_toType := (congrArg (· ≫ F₀.toType) hr).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hm'').trans hE)) }
  rw [hψ _ _ p, h₁]
  rfl

end MainEquivalence

end
