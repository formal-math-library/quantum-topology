import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ObjectClasses
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.SemilinearClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.ConstantElements

/-!
# Constant classes

Let classes over a field go to classes over an algebra `B`, and on to classes over `C` along two
maps from `B` to `C`.  If the elements of `B` with one image in `C` come from the field, so do the
classes over `B` with one image.

## Main results

* `SatakeTheory.exists_unaryClass_eq_of_isField`: classes of edges of the family of modules;
* `SatakeTheory.exists_movesTo_of_eq`: classes of sheaves.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry DerivedGeometry.Koszul InfinityCat
  LanglandsTheory LanglandsSpectral CommDGAlgCat

namespace SatakeTheory

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section Tuples

variable {X Y Z : SemifreeTuple k} {e : SSet.Edge (tupleVertex X) (tupleVertex Y)}
  {h : SSet.Edge (tupleVertex X) (tupleVertex Z)} {p : Fin X.index.card} {q : Fin Y.index.card}
  {r : Fin Z.index.card} (he : fibre (levelEdgeMap e).indexHom q = {p})
  (hh : fibre (levelEdgeMap h).indexHom r = {p}) {n : ℤ}

/-- The semilinear maps of the edges of a triangle compose. -/
theorem semilinear_comp_of_compStruct {f : SSet.Edge (tupleVertex Y) (tupleVertex Z)}
    (T : SSet.Edge.CompStruct e f h) (hf : fibre (levelEdgeMap f).indexHom r = {q})
    {g : (X.obj p).toDGModule.homology n → (Y.obj q).toDGModule.homology n}
    {g' : (Y.obj q).toDGModule.homology n → (Z.obj r).toDGModule.homology n}
    {g'' : (X.obj p).toDGModule.homology n → (Z.obj r).toDGModule.homology n}
    (hg : ∀ c, unaryClass (levelEdgeMap e) q he n (levelZeroClass X p n c) =
      levelZeroClass Y q n (g c))
    (hg' : ∀ c, unaryClass (levelEdgeMap f) r hf n (levelZeroClass Y q n c) =
      levelZeroClass Z r n (g' c))
    (hg'' : ∀ c, unaryClass (levelEdgeMap h) r hh n (levelZeroClass X p n c) =
      levelZeroClass Z r n (g'' c)) (c) : g' (g c) = g'' c := by
  refine (SemifreePair.homologyMapAlong_toLevel_bijective (Z.obj r) n).1 ?_
  refine (hg' _).symm.trans (Eq.trans ?_ (hg'' c))
  rw [← hg]
  exact unaryClass_comp T he hf hh n _

include hh in
/-- Let classes go from `X` to `Y` and on to `Z` along two edges, with flat base changes out of `X`.
If the scalars of `Y` with one image come from `X`, so do the classes. -/
theorem exists_unaryClass_eq_of_eq {f₀ f₁ : SSet.Edge (tupleVertex Y) (tupleVertex Z)}
    (T₀ : SSet.Edge.CompStruct e f₀ h) (T₁ : SSet.Edge.CompStruct e f₁ h)
    (hce : IsCoCartesianEdge (moduleFamilyProj k) e.edge)
    (hch : IsCoCartesianEdge (moduleFamilyProj k) h.edge) {ψ : X.alg.1 ⟶ Y.alg.1}
    {ψ₀ ψ₁ : Y.alg.1 ⟶ Z.alg.1} {χ : X.alg.1 ⟶ Z.alg.1}
    (hψ : (moduleFamilyToAlgebra k).app _ e.edge = (algebraEdge ψ).edge)
    (hψ₀ : (moduleFamilyToAlgebra k).app _ f₀.edge = (algebraEdge ψ₀).edge)
    (hψ₁ : (moduleFamilyToAlgebra k).app _ f₁.edge = (algebraEdge ψ₁).edge)
    (hχ : (moduleFamilyToAlgebra k).app _ h.edge = (algebraEdge χ).edge)
    (hfψ : IsFlatMap ψ) (hfχ : IsFlatMap χ)
    (hs : ∀ s, zeroHomologyMap ψ₀ s = zeroHomologyMap ψ₁ s → ∃ r, zeroHomologyMap ψ r = s)
    (hf₀ : fibre (levelEdgeMap f₀).indexHom r = {q})
    (hf₁ : fibre (levelEdgeMap f₁).indexHom r = {q})
    [Module.Free X.alg.1.zeroHomology ((X.obj p).toDGModule.homology n)]
    {y : (Y.obj q).toDGModule.homology n}
    (hy : unaryClass (levelEdgeMap f₀) r hf₀ n (levelZeroClass Y q n y) =
      unaryClass (levelEdgeMap f₁) r hf₁ n (levelZeroClass Y q n y)) :
    ∃ x, unaryClass (levelEdgeMap e) q he n (levelZeroClass X p n x) = levelZeroClass Y q n y := by
  obtain ⟨g, hg⟩ := exists_semilinear_unaryClass hψ he n
  obtain ⟨g₀, hg₀⟩ := exists_semilinear_unaryClass hψ₀ hf₀ n
  obtain ⟨g₁, hg₁⟩ := exists_semilinear_unaryClass hψ₁ hf₁ n
  obtain ⟨g', hg'⟩ := exists_semilinear_unaryClass hχ hh n
  obtain ⟨x, rfl⟩ := exists_eq_of_semilinear_eq
    (isSemilinearBaseChange_unaryClass hψ hce hfψ he hg)
    (isSemilinearBaseChange_unaryClass hχ hch hfχ hh hg')
    (semilinear_comp_of_compStruct he hh T₀ hf₀ hg hg₀ hg')
    (semilinear_comp_of_compStruct he hh T₁ hf₁ hg hg₁ hg') hs
    ((SemifreePair.homologyMapAlong_toLevel_bijective (Z.obj r) n).1
      ((hg₀ y).symm.trans (hy.trans (hg₁ y))))
  exact ⟨x, hg x⟩

end Tuples

section Algebras

variable {A B C : CommAlgCat.{u} k} {v w w' : (moduleFamily k) _⦋0⦌}

/-- The ends of an edge over a map of resolved algebras. -/
theorem exists_tupleVertex_of_edge {e : SSet.Edge v w} {f : A ⟶ B}
    (h : (moduleFamilyToAlgebra k).app _ e.edge =
      (resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :
    (∃ X : SemifreeTuple k, X.alg = resolvedObj k A ∧ tupleVertex X = v) ∧
      ∃ Y : SemifreeTuple k, Y.alg = resolvedObj k B ∧ tupleVertex Y = w := by
  replace h := h.trans (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _)
    (CategoryTheory.nerveMap_app_mk₁ (resolvedSemifree k) f))
  have key {v : (moduleFamily k) _⦋0⦌} {R} {i : Fin 2} (hv : (moduleFamily k).δ i e.edge = v)
      (hR : algebraOf ((DGAlgebra k).δ i ((moduleFamilyToAlgebra k).app _ e.edge)) = R) :
      ∃ X : SemifreeTuple k, X.alg = R ∧ tupleVertex X = v :=
    ⟨tupleOf v, (congrArg algebraOf ((congrArg _ hv.symm).trans (SSet.δ_naturality_apply
      (moduleFamilyToAlgebra k) i e.edge))).trans hR, tupleVertex_tupleOf v⟩
  exact ⟨key e.src_eq (congrArg algebraOf (congrArg ((DGAlgebra k).δ 1) h)),
    key e.tgt_eq (congrArg algebraOf (congrArg ((DGAlgebra k).δ 0) h))⟩

/-- **Constant classes.**  Let classes over a field `A` go to classes over `B` and on to classes
over `C` along two edges.  If the elements of `B` with one image in `C` come from `A`, so do the
classes. -/
theorem exists_unaryClass_eq_of_isField (hA : IsField A) {b : A ⟶ B} {a₀ a₁ : B ⟶ C} {c : A ⟶ C}
    (hb : ∀ s, a₀.hom s = a₁.hom s → ∃ r, b.hom r = s) {eb : SSet.Edge v w} {e₀ e₁ : SSet.Edge w w'}
    {ec : SSet.Edge v w'} (T₀ : SSet.Edge.CompStruct eb e₀ ec) (T₁ : SSet.Edge.CompStruct eb e₁ ec)
    (hcb : IsCoCartesianEdge (moduleFamilyProj k) eb.edge)
    (hcc : IsCoCartesianEdge (moduleFamilyProj k) ec.edge)
    (heb : (moduleFamilyToAlgebra k).app _ eb.edge =
      (resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ b))
    (he₀ : (moduleFamilyToAlgebra k).app _ e₀.edge =
      (resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ a₀))
    (he₁ : (moduleFamilyToAlgebra k).app _ e₁.edge =
      (resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ a₁))
    (hec : (moduleFamilyToAlgebra k).app _ ec.edge =
      (resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ c))
    {p : Fin (vertexTuple v).index.card} {q : Fin (vertexTuple w).index.card}
    {r : Fin (vertexTuple w').index.card} (hb' : fibre (levelEdgeMap eb).indexHom q = {p})
    (h₀ : fibre (levelEdgeMap e₀).indexHom r = {q}) (h₁ : fibre (levelEdgeMap e₁).indexHom r = {q})
    (hc : fibre (levelEdgeMap ec).indexHom r = {p}) {n : ℤ} {y : ((vertexTuple w).obj q).homology n}
    (hy : unaryClass (levelEdgeMap e₀) r h₀ n y = unaryClass (levelEdgeMap e₁) r h₁ n y) :
    ∃ x, unaryClass (levelEdgeMap eb) q hb' n x = y := by
  have hflat {D : CommAlgCat.{u} k} (f : A ⟶ D) :
      IsFlatMap (resolutionMap ((degreeZeroAlgebras k).map f)) := by
    refine isFlatMap_resolutionMap_degreeZero f ?_
    let := f.hom.toRingHom.toAlgebra
    have : Module.Free A D := free_of_isField hA
    exact inferInstanceAs (Module.Flat A D)
  have hedge {D D' : CommAlgCat.{u} k} (f : D ⟶ D') :
      (resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        (algebraEdge (R := resolvedObj k D) (S := resolvedObj k D')
          (resolutionMap ((degreeZeroAlgebras k).map f))).edge :=
    congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _)
      (CategoryTheory.nerveMap_app_mk₁ (resolvedSemifree k) f)
  obtain ⟨⟨⟨R, I, M⟩, hX, rfl⟩, ⟨S, J, N⟩, hY, rfl⟩ := exists_tupleVertex_of_edge heb
  obtain ⟨-, ⟨T, K, O⟩, hZ, rfl⟩ := exists_tupleVertex_of_edge hec
  obtain rfl : R = _ := hX
  obtain rfl : S = _ := hY
  obtain rfl : T = _ := hZ
  rw [hedge] at heb he₀ he₁ hec
  obtain ⟨y, rfl⟩ := (SemifreePair.homologyMapAlong_toLevel_bijective (N q) n).2 y
  have : Module.Free (resolvedObj k A).1.zeroHomology ((M p).toDGModule.homology n) :=
    free_of_isField ((resolvedZeroHomologyEquiv A).toMulEquiv.isField hA)
  have hs (s : (resolvedObj k B).1.zeroHomology)
      (h : zeroHomologyMap (resolutionMap ((degreeZeroAlgebras k).map a₀)) s =
        zeroHomologyMap (resolutionMap ((degreeZeroAlgebras k).map a₁)) s) :
      ∃ r, zeroHomologyMap (resolutionMap ((degreeZeroAlgebras k).map b)) r = s := by
    obtain ⟨r, hr⟩ := hb (resolvedZeroHomologyEquiv B s)
      (((resolvedZeroHomologyEquiv_natural a₀ s).symm.trans (congrArg _ h)).trans
        (resolvedZeroHomologyEquiv_natural a₁ s))
    refine ⟨(resolvedZeroHomologyEquiv A).symm r, (resolvedZeroHomologyEquiv B).injective ?_⟩
    rw [resolvedZeroHomologyEquiv_natural, RingEquiv.apply_symm_apply, hr]
  obtain ⟨x, hx⟩ := exists_unaryClass_eq_of_eq (X := ⟨resolvedObj k A, I, M⟩)
    (Y := ⟨resolvedObj k B, J, N⟩) (Z := ⟨resolvedObj k C, K, O⟩) hb' hc T₀ T₁ hcb hcc heb he₀ he₁
    hec (hflat b) (hflat c) hs h₀ h₁ hy
  exact ⟨_, hx⟩

end Algebras

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {R : O} {T : Type (u + 1)}
  [Category.{u} T] {o : T ⥤ Operation π} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ DGAlgebra k} {G : nerve (OperationTest o) ⟶ W}
  {hG : G ≫ ω = smallNerveMap (Comma.snd _ _)} {A : SheafHo ω β} {F : T ⥤ CommAlgCat.{u} k}
  (hF : G ≫ β = nerveMap (Comma.fst o (𝟭 _)) ≫ nerveMap F ≫ resolvedPoints k)

include hF in
/-- **Constant classes of sheaves.**  Let a test point over a field go to one over an algebra and on
to a third along two maps.  If the elements of the algebra with one image come from the field, so do
the classes. -/
theorem exists_movesTo_of_eq {a : Fin (π.obj R).card} {z z' z'' : T} {b : z ⟶ z'} {a₀ a₁ : z' ⟶ z''}
    (e : b ≫ a₀ = b ≫ a₁) (hz : IsField (F.obj z))
    (hb : ∀ s, (F.map a₀).hom s = (F.map a₁).hom s → ∃ r, (F.map b).hom r = s)
    {g : o.obj z ⟶ operationAt (𝟙 R) a} {g' : o.obj z' ⟶ operationAt (𝟙 R) a}
    {g'' : o.obj z'' ⟶ operationAt (𝟙 R) a} (w : o.map b ≫ g' = g) {w₀ : o.map a₀ ≫ g'' = g'}
    {w₁ : o.map a₁ ≫ g'' = g'} {η θ : ClassTuple k} (h₀ : MovesTo hG A a₀ w₀ η θ)
    (h₁ : MovesTo hG A a₁ w₁ η θ) : ∃ ξ, MovesTo hG A b w ξ η := by
  obtain ⟨s, hs, hA, y, rfl, rfl⟩ := h₀
  obtain ⟨s', hs', hA', y', hy', hθ⟩ := h₁
  have := hA.symm.trans hA'
  cases this
  cases hy'
  let x := levelPart (ComposableArrows.mk₀ R) 0 a
  let f : (⟨z, x, g⟩ : PartTest o (ComposableArrows.mk₀ R)) ⟶ ⟨z', x, g'⟩ := pointMap b w
  let f₀ : (⟨z', x, g'⟩ : PartTest o (ComposableArrows.mk₀ R)) ⟶ ⟨z'', x, g''⟩ := pointMap a₀ w₀
  let f₁ : (⟨z', x, g'⟩ : PartTest o (ComposableArrows.mk₀ R)) ⟶ ⟨z'', x, g''⟩ := pointMap a₁ w₁
  obtain ⟨T₀⟩ := nonempty_compStruct_testPath hG f f₀
  obtain ⟨T₁⟩ := nonempty_compStruct_testPath hG f f₁
  rw [show f ≫ f₁ = f ≫ f₀ from CommaMorphism.ext e.symm rfl] at T₁
  -- there is one position
  have hsub {z : T} (g : o.obj z ⟶ operationAt (𝟙 R) a) :
      Subsingleton (Fin (vertexTuple (s.app _ (testPart hG ⟨z, x, g⟩).point)).index.card) :=
    ⟨fun q q' => (valuePosition hG hs _).injective
      ((valuePosition_levelPart hG hs g q).trans (valuePosition_levelPart hG hs g q').symm)⟩
  have hfib {z z' : T} {g : o.obj z ⟶ operationAt (𝟙 R) a} {g' : o.obj z' ⟶ operationAt (𝟙 R) a}
      (f : (⟨z, x, g⟩ : PartTest o (ComposableArrows.mk₀ R)) ⟶ ⟨z', x, g'⟩) (p q) :
      fibre (levelEdgeMap (testEdge hG s f)).indexHom q = {p} := by
    obtain ⟨i, hi⟩ := exists_fibre_testEdge_eq hG hs (f := f) rfl q
    rw [hi, (hsub g).elim i p]
  have hα {c c' : PartTest o (ComposableArrows.mk₀ R)} (f : c ⟶ c') :
      (moduleFamilyToAlgebra k).app _ (testEdge hG s f).edge =
        (resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ (F.map f.left)) :=
    (toAlgebra_testEdge hG hs hF f).trans
      (congrArg ((resolvedPoints k).app _) (CategoryTheory.nerveMap_app_mk₁ F f.left))
  have key (p : Fin (vertexTuple (s.app _ (testPart hG ⟨z, x, g⟩).point)).index.card)
      (q : Fin (vertexTuple (s.app _ (testPart hG ⟨z', x, g'⟩).point)).index.card) :
      ∃ c, unaryClass (levelEdgeMap (testEdge hG s f)) q (hfib f p q) (y q).1 c = (y q).2 := by
    obtain ⟨r, -⟩ := exists_indexHom_testEdge_eq hG hs (f := f₀) (valuePosition_mem hG hs _ q)
      (positionMap_le_refl _)
    have h := congrFun (eq_of_heq (ClassTuple.mk.inj hθ).2) r
    rw [degreeValue_of_fibre_eq _ _ (hfib f₀ q r), degreeValue_of_fibre_eq _ _ (hfib f₁ q r)] at h
    exact exists_unaryClass_eq_of_isField hz hb (T₀.map s) (T₁.map s)
      (isCoCartesianEdge_testEdge hG hs f rfl) (isCoCartesianEdge_testEdge hG hs (f ≫ f₀) rfl)
      (hα f) (hα f₀) (hα f₁) (hα (f ≫ f₀)) (hfib f p q) (hfib f₀ q r) (hfib f₁ q r)
      (hfib (f ≫ f₀) p r) (eq_of_heq (Sigma.mk.inj h).2)
  choose c hc using key
  choose q _ using fun p : Fin (vertexTuple (s.app _ (testPart hG ⟨z, x, g⟩).point)).index.card =>
    exists_indexHom_testEdge_eq hG hs (f := f) (valuePosition_mem hG hs _ p) (positionMap_le_refl _)
  refine ⟨⟨_, fun p => ⟨(y (q p)).1, c p (q p)⟩⟩, s, hs, hA, _, rfl,
    congrArg (ClassTuple.mk _) (funext fun j => ?_)⟩
  obtain ⟨p, hp⟩ := exists_fibre_testEdge_eq hG hs (f := f) rfl j
  rw [degreeValue_of_fibre_eq _ _ (hfib f p j)]
  obtain rfl := (hsub g').elim (q p) j
  exact Sigma.ext rfl (heq_of_eq (hc p _).symm)

end SatakeTheory
