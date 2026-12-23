import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SatakeWindows

/-!
# The transition of the members between two levels

The members of a map of objects at two consecutive levels commute with the transition isomorphisms
of the objects.  So a functor between the windows of the levels `c` and `c + 1` whose lifts are
naturally the inclusion of windows takes the members of level `c`, naturally, to those of level
`c + 1`.

## Main results

* `LanglandsSatake.memberMap_succ`
* `LanglandsSatake.exists_member_transition`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] smooth_latticeAmbient smooth_graphAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) {c : ℕ}

/-- A natural isomorphism found on the lifts: the functor `T` takes the members `M` to the members
`M'` when their images under the fully faithful `ι' ⋙ G` correspond. -/
private theorem exists_iso_of_lifts {S S' W W' A A' B : Type*} [Category* S] [Category* S']
    [Category* W] [Category* W'] [Category* A] [Category* A'] [Category* B] {M : S ⥤ W}
    {M' : S' ⥤ W'} {I : S ⥤ S'} {T : W ⥤ W'} {ι : W ⥤ A} {ι' : W' ⥤ A'} {p : A ⥤ A'}
    {Q G : A' ⥤ B} (ε : T ⋙ ι' ⋙ G ≅ ι ⋙ p ⋙ Q) (l : ι' ⋙ G ≅ ι' ⋙ Q)
    (θ : ∀ X, p.obj (ι.obj (M.obj X)) ≅ ι'.obj (M'.obj (I.obj X)))
    (hθ : ∀ {X Y : S} (f : X ⟶ Y), p.map (ι.map (M.map f)) ≫ (θ Y).hom =
      (θ X).hom ≫ ι'.map (M'.map (I.map f)))
    (hι : ∀ Y Y', Function.Bijective fun f : Y ⟶ Y' => ι'.map f)
    (hG : ∀ Y Y', Function.Bijective fun f : ι'.obj Y ⟶ ι'.obj Y' => G.map f) :
    ∃ s : M ⋙ T ≅ I ⋙ M', ∀ X, (ι' ⋙ G).map (s.hom.app X) =
      ε.hom.app (M.obj X) ≫ Q.map (θ X).hom ≫ l.inv.app (M'.obj (I.obj X)) := by
  let L := ι' ⋙ G
  have hb : ∀ Y Y', Function.Bijective fun f : Y ⟶ Y' => L.map f := fun Y Y' =>
    (hG Y Y').comp (hι Y Y')
  have : L.Faithful := ⟨fun {Y Y'} => (hb Y Y').1⟩
  have : L.Full := ⟨fun {Y Y'} => (hb Y Y').2⟩
  let t : (M ⋙ T) ⋙ L ≅ (I ⋙ M') ⋙ L :=
    NatIso.ofComponents (fun X => ε.app (M.obj X) ≪≫ Q.mapIso (θ X) ≪≫
      (l.app (M'.obj (I.obj X))).symm) fun {X Y} f => by
      have h1 := ε.hom.naturality (M.map f)
      have h2 := congrArg Q.map (hθ f)
      have h3 := l.inv.naturality (M'.map (I.map f))
      simp only [Functor.comp_map, Functor.map_comp] at h1 h2 h3 ⊢
      simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
      refine (reassoc_of% h1) _ |>.trans (congrArg (ε.hom.app (M.obj X) ≫ ·) ?_)
      exact (reassoc_of% h2) _ |>.trans (congrArg (_ ≫ ·) h3)
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful L).whiskeringRight _).preimageIso t,
    fun A => ((Functor.FullyFaithful.ofFullyFaithful L).map_preimage _)⟩

/-- **The members of a map commute with the transition isomorphisms.** -/
theorem memberMap_succ {A B : ρ.SatakeCategory P} (hA : satakeLevel ρ P A ≤ c - 0)
    (hB : satakeLevel ρ P B ≤ c - 0) (hA' : satakeLevel ρ P A ≤ c + 1 - 0)
    (hB' : satakeLevel ρ P B ≤ c + 1 - 0) (f : A ⟶ B) :
    (pushforwardDModule (ρ.ambientInclusion c k)).map (memberMap ρ P hA hB f) ≫
        (B.obj.iso c (start_le_of_satakeLevel_le hB)).hom =
      (A.obj.iso c (start_le_of_satakeLevel_le hA)).hom ≫ memberMap ρ P hA' hB' f := by
  have hsA := start_le_of_satakeLevel_le hA
  have hsB := start_le_of_satakeLevel_le hB
  obtain ⟨g, hg, hgc⟩ := StableSystemCat.exists_germ_extend (R := k) hsA hsB
    (memberMap ρ P hA hB f)
  have h0 : StableSystemCat.germ g = f.hom := by
    rw [StableSystemCat.germ_eq_extendHom hsA hsB hgc, hg]
    exact extendHom_memberMap ρ P hA hB f
  have h1 : g.1 (c + 1) = memberMap ρ P hA' hB' f :=
    (bijective_extendHom_member (start_le_of_satakeLevel_le hA')
      (start_le_of_satakeLevel_le hB')).1
      (((StableSystemCat.germ_eq_extendHom _ _ fun i hi =>
        hgc i ((Nat.le_succ c).trans hi)).symm.trans h0).trans
          (extendHom_memberMap ρ P hA' hB' f).symm)
  have h2 := hgc c le_rfl hsA hsB
  rw [hg, h1] at h2
  exact h2

/-- The objects of level `c` among those of level `c + 1`. -/
abbrev levelInclusion (c : ℕ) :
    ObjectProperty.FullSubcategory
        (fun A => satakeLevel ρ P A ≤ c - 0 : ObjectProperty (ρ.SatakeCategory P)) ⥤
      ObjectProperty.FullSubcategory
        (fun A => satakeLevel ρ P A ≤ c + 1 - 0 : ObjectProperty (ρ.SatakeCategory P)) :=
  ObjectProperty.ιOfLE fun _ hA => Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ c) 0)

variable
  (T : (windowModules ρ P 0 c).FullSubcategory ⥤ (windowModules ρ P 0 (c + 1)).FullSubcategory)
  (l : (windowModules ρ P 0 (c + 1)).ι ⋙ graphLift ρ 0 (c + 1) ≅
    (windowModules ρ P 0 (c + 1)).ι ⋙ modulePullback (graphLattice ρ 0 (c + 1)))
  (ε : T ⋙ moduleWindowLift ρ P 0 (c + 1) ≅ (windowModules ρ P 0 c).ι ⋙
    pushforwardDModule (ρ.ambientInclusion c k) ⋙ modulePullback (graphLattice ρ 0 (c + 1)))

/-- **The transition of the members**: a functor whose lifts are the inclusion of windows takes
the members to the members, with lifts the transition isomorphisms. -/
theorem exists_member_transition :
    ∃ s : memberFunctor ρ P c.zero_le ⋙ T ≅
        levelInclusion ρ P c ⋙ memberFunctor ρ P (c + 1).zero_le,
      ∀ A, (moduleWindowLift ρ P 0 (c + 1)).map (s.hom.app A) =
        ε.hom.app ((memberFunctor ρ P c.zero_le).obj A) ≫
          (modulePullback (graphLattice ρ 0 (c + 1))).map
            (A.obj.obj.iso c (start_le_of_satakeLevel_le A.property)).hom ≫
          l.inv.app ((memberFunctor ρ P (c + 1).zero_le).obj ((levelInclusion ρ P c).obj A)) :=
  exists_iso_of_lifts (M := memberFunctor ρ P c.zero_le) (M' := memberFunctor ρ P (c + 1).zero_le)
    (I := levelInclusion ρ P c) ε l
    (fun A => A.obj.obj.iso c (start_le_of_satakeLevel_le A.property))
    (fun {A B} f => memberMap_succ ρ P A.property B.property ((levelInclusion ρ P c).obj A).property
      ((levelInclusion ρ P c).obj B).property f.hom)
    (fun _ _ => (ObjectProperty.fullyFaithfulι _).homEquiv.bijective)
    fun Y Y' => bijective_graphLift_zero_map ρ (c + 1) Y.property.2.1.isZeroOn_compl
      Y'.property.2.1.isZeroOn_compl

end SatakePackage.LanglandsSatake

end
