import Canon.Lemmas.MainEquivalence.MovingDivisors.OffArrows
import Canon.Lemmas.MainEquivalence.Push.PartArrows

/-!
# The loops of a bundle with a push

A bundle whose type is pushed along a section of a line agrees with its push where the section has
no zeros, and so do the bundles that are induced along a homomorphism of groups. The loops of this
arrow are those of the modification of the push, at its framed points.

## Main results

* `MainEquivalence.inducedRestriction_hom_eq`: inverse maps of induced bundles.
* `MainEquivalence.TypePush.Push.isOffMap_induced`: the arrow is inverse to the modification.
* `MainEquivalence.TypePush.Push.hasLoops_induced`: the loops of the arrow.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.MainEquivalence

namespace MainEquivalence

section Induced

variable {B : Scheme.{u}} {P G : Over B} [GrpObj P] [GrpObj G] (j : P ⟶ G) [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {Y₀ Y V W : Over B}
  {F : SchemeTorsor P Y₀} {E : SchemeTorsor P Y} {v : V ⟶ Y} {v₀ : V ⟶ Y₀} {w : W ⟶ Y}
  {w₀ : W ⟶ Y₀}

/-- If maps between two bundles over parts of their bases are inverse to each other, so are those of
the induced bundles. -/
theorem inducedRestriction_hom_eq (a : MapOver v (F.pullback v₀) E)
    (b : MapOver w₀ (E.pullback w) F)
    (h₀ : ∀ {T : Over B} (p : T ⟶ V) (q : T ⟶ W), q ≫ w = p ≫ v → q ≫ w₀ = p ≫ v₀)
    (h : ∀ {T : Over B} (x : T ⟶ (F.pullback v₀).tot) (y : T ⟶ (E.pullback w).tot),
      y ≫ E.pullbackFst w = x ≫ a.hom → y ≫ b.hom = x ≫ F.pullbackFst v₀)
    {T : Over B} {x : T ⟶ ((inducedAlong j F).pullback v₀).tot}
    {y : T ⟶ ((inducedAlong j E).pullback w).tot}
    (hxy : y ≫ (inducedAlong j E).pullbackFst w = x ≫ (inducedRestriction j a).hom) :
    y ≫ (inducedRestriction j b).hom = x ≫ (inducedAlong j F).pullbackFst v₀ := by
  let p := x ≫ ((inducedAlong j F).pullback v₀).proj
  let q := y ≫ ((inducedAlong j E).pullback w).proj
  have hq : q ≫ w = p ≫ v := by
    have h₁ := congrArg (· ≫ (inducedAlong j E).proj) hxy
    simp only [Category.assoc, SchemeTorsor.pullbackFst_proj,
      (inducedRestriction j a).isPullback.w] at h₁
    exact (Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm)
  let A := inducedMapOver j (.ofPullback F v₀)
  let C := inducedMapOver j (.ofPullback (F.pullback v₀) p)
  let l := A.lift (.ofPullback _ v₀) (𝟙 _) (Category.id_comp _)
  let l' := C.lift (.ofPullback _ p) (𝟙 _) (Category.id_comp _)
  have hl : l.hom ≫ A.hom = (inducedAlong j F).pullbackFst v₀ := MapOver.lift_hom_fst ..
  have hl' : l'.hom ≫ C.hom = (inducedAlong j (F.pullback v₀)).pullbackFst p :=
    MapOver.lift_hom_fst ..
  -- the first point, on the bundle induced from its restriction to the points
  have hp : (x ≫ l.hom) ≫ (inducedAlong j (F.pullback v₀)).proj = 𝟙 T ≫ p := by
    rw [Category.assoc, l.isPullback.w, Category.comp_id, Category.id_comp]
  let z := ((inducedAlong j (F.pullback v₀)).isPullback_pullbackFst p).lift (x ≫ l.hom) (𝟙 T) hp
  have hz : z ≫ (inducedAlong j (F.pullback v₀)).pullbackFst p = x ≫ l.hom := IsPullback.lift_fst ..
  have hz' : z ≫ ((inducedAlong j (F.pullback v₀)).pullback p).proj = 𝟙 T := IsPullback.lift_snd ..
  let R := (inducedMapOver j a).restrict q hq
  have hR : z ≫ R.hom = y := by
    apply ((inducedAlong j E).isPullback_pullbackFst w).hom_ext
    · rw [Category.assoc, MapOver.restrict_hom_fst, reassoc_of% hz, hxy]
      rfl
    · rw [Category.assoc, R.isPullback.w, reassoc_of% hz']
  let m := (MapOver.ofPullback (F.pullback v₀) p).comp (.ofPullback F v₀)
  have hm : (inducedRestriction j m).hom = l'.hom ≫ C.hom ≫ A.hom := congrArg (l'.hom ≫ ·)
    (congrArg MapOver.hom (inducedMapOver_compOver (π := j) (.ofPullback (F.pullback v₀) p)
      (.ofPullback F v₀) rfl))
  have key := restrict_inducedRestriction j b a q hq (h₀ p q hq) (m' := m)
    (h _ _ (MapOver.restrict_hom_fst _ _ hq))
  rw [← hR, Category.assoc, key, hm, reassoc_of% hl', reassoc_of% hz, hl]

end Induced

section Off

variable {k : Type u} [CommRing k] {P : Over (Spec (CommRingCat.of k))} [GrpObj P]
  {c : Contraction P} {Y Y₀ V V' : Over (Spec (CommRingCat.of k))}
  {L : SchemeTorsor (lineUnits k) Y} {s : SectionOfLine L} {E : SchemeTorsor P Y} {q : Y ⟶ Y₀}
  {F : SchemeTorsor P Y₀} {m : PushMap c s E q F} {v : V ⟶ Y}
  {a : MapOver v (F.pullback (v ≫ q)) E} {v' : V' ⟶ Y} {a' : MapOver v' (F.pullback (v' ≫ q)) E}

/-- The isomorphism with the push over a smaller part. -/
theorem PushMap.IsOffMap.precomp (ha : m.IsOffMap v a) {T : Over (Spec (CommRingCat.of k))}
    {p : T ⟶ V} {w : T ⟶ Y} (hp : p ≫ v = w)
    {o : MapOver p (F.pullback (w ≫ q)) (F.pullback (v ≫ q))}
    (ho : o.hom ≫ F.pullbackFst (v ≫ q) = F.pullbackFst (w ≫ q)) :
    m.IsOffMap w (o.compOver a hp) := fun x u r h₁ h₂ h₃ =>
  (Category.assoc _ _ _).symm.trans (ha x u (r ≫ o.hom) h₁ (by rw [Category.assoc, ho, h₂]) (by
    rw [Category.assoc, o.isPullback.w_assoc, hp, h₃]))

/-- Points of the push with the same image in the bundle agree. -/
theorem PushMap.IsOffMap.fst_eq (ha : m.IsOffMap v a) (ha' : m.IsOffMap v' a')
    (hs : ∃ u, L.pullbackFst v' ≫ s.toFun = u ≫ lineUnitsInclusion k)
    {T : Over (Spec (CommRingCat.of k))} {x : T ⟶ (F.pullback (v ≫ q)).tot}
    {y : T ⟶ (F.pullback (v' ≫ q)).tot} (h : x ≫ a.hom = y ≫ a'.hom) :
    x ≫ F.pullbackFst (v ≫ q) = y ≫ F.pullbackFst (v' ≫ q) := by
  let p := x ≫ (F.pullback (v ≫ q)).proj
  let p' := y ≫ (F.pullback (v' ≫ q)).proj
  let w := p' ≫ v'
  have hp : p ≫ v = w := by
    have h₁ := congrArg (· ≫ E.proj) h
    simp only [Category.assoc, a.isPullback.w, a'.isPullback.w] at h₁
    exact (Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm)
  have hq : p ≫ v ≫ q = w ≫ q := by rw [reassoc_of% hp]
  have hq' : p' ≫ v' ≫ q = w ≫ q := (Category.assoc _ _ _).symm
  let o := (MapOver.ofPullback F (v ≫ q)).lift (.ofPullback F (w ≫ q)) p hq
  let o' := (MapOver.ofPullback F (v' ≫ q)).lift (.ofPullback F (w ≫ q)) p' hq'
  have ho : o.hom ≫ F.pullbackFst (v ≫ q) = F.pullbackFst (w ≫ q) := MapOver.lift_hom_fst _ _ _ hq
  have ho' : o'.hom ≫ F.pullbackFst (v' ≫ q) = F.pullbackFst (w ≫ q) :=
    MapOver.lift_hom_fst _ _ _ hq'
  have hsw : ∃ u, L.pullbackFst w ≫ s.toFun = u ≫ lineUnitsInclusion k := by
    obtain ⟨u, hu⟩ := hs
    have hl := MapOver.lift_hom_fst (MapOver.ofPullback L v') (.ofPullback L w) p' rfl
    exact ⟨_ ≫ u, (congrArg (· ≫ s.toFun) hl.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hu).trans (Category.assoc _ _ _).symm))⟩
  have e := congrArg MapOver.hom ((m.existsUnique_isOffMap hsw).unique (ha.precomp hp ho)
    (ha'.precomp rfl ho'))
  let z := o.isPullback.lift x (𝟙 T) (Category.id_comp p).symm
  let z' := o'.isPullback.lift y (𝟙 T) (Category.id_comp p').symm
  have hz : z ≫ o.hom = x := IsPullback.lift_fst ..
  have hz' : z' ≫ o'.hom = y := IsPullback.lift_fst ..
  have key : z = z' := by
    refine (o.compOver a hp).isPullback.hom_ext ?_ ((IsPullback.lift_snd _ _ _ _).trans
      (IsPullback.lift_snd _ _ _ _).symm)
    refine Eq.trans ?_ (congrArg (z' ≫ ·) e.symm)
    show z ≫ o.hom ≫ a.hom = z' ≫ o'.hom ≫ a'.hom
    rw [reassoc_of% hz, reassoc_of% hz', h]
  exact (congrArg (· ≫ _) hz).symm.trans ((Category.assoc _ _ _).trans ((congrArg (z ≫ ·) ho).trans
    ((congrArg (· ≫ F.pullbackFst (w ≫ q)) key).trans ((congrArg (z' ≫ ·) ho').symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hz'))))))

end Off

open PartialBundle

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FinitePresentation k H] {X M : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj M] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {π : hopfGroup k H' ⟶ M} [IsMonHom π]
  {c : Contraction (hopfGroup k H')} {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) (j : hopfGroup k H' ⟶ hopfGroup k H) [IsMonHom j]

/-- Where the section has no zeros, the arrow from the induced bundle of the push to that of the
bundle is inverse to the induced modification. -/
theorem TypePush.Push.isOffMap_induced {E : BundlesOfType X π V₀} {Z : BundlesOfType X π V}
    (p : t.Push c Z E) {f : S ⟶ E.right.algebra}
    {β : restriction (p := s.partToBase) s.partToCurve ((inducedFunctor X j).obj E.right) f ⟶
      restriction s.partToCurve ((inducedFunctor X j).obj Z.right) (r.base ≫ Z.hom.map)}
    (hβ : β.torsor.hom ≫ ((inducedFunctor X j).obj E.right).torsor.pullbackFst _ =
      (inducedRestriction j (p.toPushed r)).hom)
    {J : Type u} [Fintype J] {F : J → FramedPoint E.right}
    {a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) p.base.hom))
      (E.right.torsor.pullback (offToBase _ p.base.hom)) Z.right.torsor}
    (ha : p.map.IsOffMap _ a) :
    IsOffMap β ((⟨p.base.hom, Z.right.torsor, a⟩ :
      Modification _ (fun i => (F i).point) E.right.torsor).induced j).off := fun x y hxy => by
  refine (congrArg (y ≫ ·) hβ).trans (inducedRestriction_hom_eq j a (p.toPushed r)
    (fun q q' h => ?_) (fun z z' h => ?_) hxy)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))
  · let i := (p.offMap r).lift (.ofPullback _ _) (𝟙 _) (Category.id_comp _)
    have hi : i.hom ≫ (p.offMap r).hom = Z.right.torsor.pullbackFst _ := MapOver.lift_hom_fst ..
    have hs := SectionOfLine.exists_units_partMap (s := s) (f := r.base ≫ Z.hom.map)
      (s' := t.sec.pullback (X ◁ (algSpec (.of k)).map Z.hom.map.op))
      ((MapOver.ofPullback t.line _).compOver r.line (whiskerLeft_algSpec_comp X _ _))
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) r.comp_toFun))
    exact (Category.assoc _ _ _).symm.trans (ha.fst_eq (p.isOffMap_offMap r) hs (x := z)
      (y := z' ≫ i.hom) (h.symm.trans ((congrArg (z' ≫ ·) hi).symm.trans
        (Category.assoc _ _ _).symm))).symm

variable [IsAlgClosed k] in
/-- **The loops of a bundle with a push**: where the section has no zeros, the arrow from the
induced bundle of the push to that of the bundle has the loops of the induced modification. -/
theorem TypePush.Push.hasLoops_induced {E : BundlesOfType X π V₀} {Z : BundlesOfType X π V}
    (p : t.Push c Z E) {f : S ⟶ E.right.algebra}
    {β : restriction (p := s.partToBase) s.partToCurve ((inducedFunctor X j).obj E.right) f ⟶
      restriction s.partToCurve ((inducedFunctor X j).obj Z.right) (r.base ≫ Z.hom.map)}
    (hβ : β.map = p.base) (hβ' : β.torsor.hom ≫
      ((inducedFunctor X j).obj E.right).torsor.pullbackFst _ =
        (inducedRestriction j (p.toPushed r)).hom)
    {J : Type u} [Fintype J] {F : J → FramedPoint E.right}
    {a : MapOver (graphsComplementι (paramTuple (fun i => (F i).point) p.base.hom))
      (E.right.torsor.pullback (offToBase _ p.base.hom)) Z.right.torsor}
    (ha : p.map.IsOffMap _ a) {l : J → LoopGroup k H Z.right.algebra}
    (hl : ∀ i, ((F i).induced j).HasClass ((⟨p.base.hom, Z.right.torsor, a⟩ :
      Modification _ (fun i => (F i).point) E.right.torsor).induced j)
        (loopTorsorClass k H _ (l i))) :
    HasLoops β (fun i => (F i).induced j) l := by
  obtain ⟨b, hb, b'⟩ := β
  obtain rfl : b = p.base := hβ
  exact ⟨_, p.isOffMap_induced r j hβ' ha, hl⟩

end MainEquivalence

end
