import Canon.Lemmas.MainEquivalence.DegreeParts.PieceSums

/-!
# Maps to the unit under monoidal functors

A monoidal functor carries a map to the unit to a map to the unit.  This is compatible with
composition, and a universal arrow for the functor determines maps to the unit.  A universal arrow
whose restrictions determine the maps out of its target exhibits the target as a coproduct, also
after a functor that keeps coproducts.

## Main results

* `MainEquivalence.map_comp_η_of_comp`: composites of monoidal functors.
* `MainEquivalence.exists_comp_map_η`: universal arrows.
* `MainEquivalence.nonempty_isColimit_restrictArrow`: coproducts.
-/

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  SatakeTheory.MainEquivalence

namespace MainEquivalence

/-- Maps to the unit from a universal arrow. -/
theorem exists_comp_map_η {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {A : D} {B : C} {u : A ⟶ F.obj B}
    (hu : F.IsUniversalArrowTo u) (y : A ⟶ 𝟙_ D) : ∃ β : B ⟶ 𝟙_ C, u ≫ F.map β ≫ η F = y := by
  obtain ⟨β, hβ⟩ := (hu (𝟙_ C)).2 (y ≫ ε F)
  exact ⟨β, by simpa using congrArg (· ≫ η F) hβ⟩

/-- Maps to the unit, under a composite of monoidal functors. -/
theorem map_comp_η_of_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] {F : C ⥤ D} [F.Monoidal]
    {G : D ⥤ E} [G.Monoidal] {H : C ⥤ E} [H.Monoidal] (d : F ⋙ G ≅ H) [NatTrans.IsMonoidal d.hom]
    (hd : ∀ A, ∃ h, d.hom.app A = eqToHom h) {A : C} (α : A ⟶ 𝟙_ C) {B : E} {B' : D}
    (hB : B = H.obj A) (hB' : B' = F.obj A) (h : B = G.obj B') :
    eqToHom hB ≫ H.map α ≫ η H = eqToHom h ≫ G.map (eqToHom hB' ≫ F.map α ≫ η F) ≫ η G := by
  subst hB hB'
  have h₁ : d.hom.app (𝟙_ _) ≫ η H = G.map (η F) ≫ η G := by
    rw [← cancel_epi (ε (F ⋙ G)), NatTrans.IsMonoidal.unit_assoc (τ := d.hom),
      Functor.Monoidal.ε_η]
    exact (Functor.Monoidal.ε_η (F ⋙ G)).symm
  have h₂ := d.hom.naturality α
  obtain ⟨_, hp⟩ := hd A
  dsimp only [Functor.comp_map] at h₂
  simp only [Functor.map_comp, Category.assoc, ← h₁]
  rw [reassoc_of% h₂, hp]
  simp

/-- Equal composites with maps to the unit, under a monoidal functor `n`. -/
theorem comp_map_η_eq {𝓑 𝓒 𝓟 𝓡 𝓢 𝓢' 𝓩 : Type*} [Category* 𝓑] [Category* 𝓒] [Category* 𝓟]
    [Category* 𝓡] [Category* 𝓢] [Category* 𝓢'] [Category* 𝓩] [MonoidalCategory 𝓡]
    [MonoidalCategory 𝓢] [MonoidalCategory 𝓢'] [MonoidalCategory 𝓩] {v : 𝓑 ⥤ 𝓟} {q : 𝓒 ⥤ 𝓟}
    {p : 𝓟 ⥤ 𝓢'} {n : 𝓢' ⥤ 𝓡} [n.Monoidal] {r : 𝓢 ⥤ 𝓢'} [r.Monoidal] {r' : 𝓢 ⥤ 𝓡} [r'.Monoidal]
    {f : 𝓩 ⥤ 𝓢'} [f.Monoidal] {f' : 𝓩 ⥤ 𝓡} [f'.Monoidal] (d : r ⋙ n ≅ r')
    [NatTrans.IsMonoidal d.hom] (hd : ∀ A, ∃ h, d.hom.app A = eqToHom h) (e : f ⋙ n ≅ f')
    [NatTrans.IsMonoidal e.hom] (he : ∀ A, ∃ h, e.hom.app A = eqToHom h) {N : 𝓑} {M : 𝓒}
    {m : v.obj N ⟶ q.obj M} {A : 𝓢} {β : A ⟶ 𝟙_ 𝓢} {B : 𝓩} {α : B ⟶ 𝟙_ 𝓩}
    {hA : p.obj (q.obj M) = r.obj A} {hB : p.obj (v.obj N) = f.obj B}
    (H : p.map m ≫ eqToHom hA ≫ r.map β ≫ η r = eqToHom hB ≫ f.map α ≫ η f) {N' M' : 𝓡}
    {m' : N' ⟶ M'} {h₁ : N' = n.obj (p.obj (v.obj N))} {h₂ : n.obj (p.obj (q.obj M)) = M'}
    (hm : m' = eqToHom h₁ ≫ n.map (p.map m) ≫ eqToHom h₂) (hA' : M' = r'.obj A)
    (hB' : N' = f'.obj B) :
    m' ≫ eqToHom hA' ≫ r'.map β ≫ η r' = eqToHom hB' ≫ f'.map α ≫ η f' := by
  rw [map_comp_η_of_comp d hd β hA' hA h₂.symm, map_comp_η_of_comp e he α hB' hB h₁, ← H, hm]
  simp

/-- Families of functors that are bijective on maps, compared along equivalences. -/
theorem bijective_map_of_equivalences {I C C' D D' : Type*} [Category* C] [Category* C']
    [Category* D] [Category* D'] {F : I → (C ⥤ D)} {F' : I → (C' ⥤ D')} {S : C ⥤ C'} {T : D ⥤ D'}
    [S.IsEquivalence] [T.Full] [T.Faithful] (e : ∀ i, F i ⋙ T ≅ S ⋙ F' i)
    (h : ∀ x y, Function.Bijective fun (ψ : x ⟶ y) i => (F i).map ψ) (x y : C') :
    Function.Bijective fun (ψ : x ⟶ y) i => (F' i).map ψ := by
  let a := S.objObjPreimageIso x
  let b := S.objObjPreimageIso y
  refine (Function.Bijective.of_comp_iff _ ((a.homCongr b).bijective.comp
    (Functor.FullyFaithful.ofFullyFaithful S).homEquiv.bijective)).1 ?_
  refine (congrArg Function.Bijective (funext fun φ => funext fun i => ?_)).mpr
    ((Equiv.piCongrRight fun i => (Functor.FullyFaithful.ofFullyFaithful T).homEquiv.trans
      (((e i).app _ ≪≫ (F' i).mapIso a).homCongr ((e i).app _ ≪≫ (F' i).mapIso b))).bijective.comp
        (h _ _))
  simpa using congrArg (fun f => (F' i).map a.inv ≫ f ≫ (F' i).map b.hom)
    (NatIso.naturality_1 (e i) φ).symm

/-- **Coproducts of restrictions** of one arrow, under a functor `s` that keeps coproducts. -/
theorem nonempty_isColimit_restrictArrow {I 𝓒 𝓟 𝓤 𝓣 : Type*} [Category* 𝓒] [Category* 𝓟]
    [Category* 𝓤] [Category* 𝓣] {q : 𝓒 ⥤ 𝓟} {J : I → (𝓟 ⥤ 𝓤)} {j : 𝓒 ⥤ 𝓤} {h : ∀ i, q ⋙ J i = j}
    {L : 𝓟} {M : 𝓒} {m : L ⟶ q.obj M}
    (H : ∀ Z, Function.Bijective fun (φ : j.obj M ⟶ Z) i => restrictArrow (J i) (h i) m ≫ φ)
    (s : 𝓤 ⥤ 𝓣) [PreservesColimitsOfShape (Discrete I) s] {c : I → (𝓟 ⥤ 𝓣)}
    (hc : ∀ i, J i ⋙ s = c i) {b : 𝓒 ⥤ 𝓣} (hb : j ⋙ s = b) {A : I → 𝓣}
    (hA : ∀ i, A i = (c i).obj L) (h' : ∀ i, (c i).obj (q.obj M) = b.obj M) :
    Nonempty (IsColimit (Cofan.mk (b.obj M) fun i =>
      eqToHom (hA i) ≫ (c i).map m ≫ eqToHom (h' i))) := by
  obtain rfl := funext hA
  obtain rfl : (fun i => J i ⋙ s) = c := funext hc
  subst hb
  have key := isColimitCofanMkObjOfIsColimit s _ (fun i => restrictArrow (J i) (h i) m)
    (Cofan.IsColimit.mk _ (fun t => ((H t.pt).2 t.inj).choose)
      (fun t i => congrFun ((H t.pt).2 t.inj).choose_spec i) fun t _ ht => (H t.pt).1
        (funext fun i => (ht i).trans (congrFun ((H t.pt).2 t.inj).choose_spec i).symm))
  refine (congrArg (fun e => Nonempty (IsColimit (Cofan.mk _ e))) (funext fun i => ?_)).mp ⟨key⟩
  simp [restrictArrow, eqToHom_map]

end MainEquivalence
