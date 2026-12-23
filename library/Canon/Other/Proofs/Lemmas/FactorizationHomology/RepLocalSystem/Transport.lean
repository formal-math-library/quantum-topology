import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.BoxFunctor
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.Monodromy
import Canon.Other.Proofs.Lemmas.Topology.PiLoops

/-!
# Transport of a system of discs

Through the boxes, a system of discs gives a functor on the fundamental groupoid of every finite
power of the space. At the constant families it is a monodromy datum for the fundamental group on
the value at one point, and compatible maps of systems intertwine these data.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace Canon

universe v w u

open AlgebraicRep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {n : ℕ} {M : Type u}
  [TopologicalSpace M] {I J : Type u} {E : Type w} [Category.{v} E] (T : DiscSystem G n M E)
  [IsHausdorffLocallyEuclidean n M]

/-- Pulling a family of points back along a map of index types. -/
def DiscBox.reindexMap (M : Type u) [TopologicalSpace M] (f : I → J) : C(J → M, I → M) :=
  ⟨fun x => x ∘ f, by fun_prop⟩

namespace DiscSystem

variable [Finite I] [Finite J]

/-- The local system of a system of discs on families of points. -/
def localSystem (I : Type u) [Finite I] :
    LocalSystemExtension (DiscBox.box (n := n) (M := M) (I := I)) (T.boxFunctor I) :=
  LocalSystemExtension.extend _ DiscBox.isDownDirectedCover'

/-- The value of a system of discs at a finite family of points. -/
abbrev stalkAt (x : I → M) : AlgebraicRep (groupFunctorPi k G I) ⥤ E :=
  (T.localSystem I).functor.obj ⟨x⟩

/-- Pulling back along a map of index types commutes with the transitions between boxes. -/
def pullDiagramIso (f : I → J) :
    (DiscBox.reindex (n := n) (M := M) f).monotone.functor ⋙ T.boxFunctor I ≅
      T.boxFunctor J ⋙ (Functor.whiskeringLeft _ _ E).obj (restrict (groupFunctorPiMap G f)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} h => by
    ext W
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (T.boxMap ((DiscBox.reindex f).monotone (leOfHom h))).app W =
      (T.boxMap (leOfHom h)).app ((restrict (groupFunctorPiMap G f)).obj W)
    rw [boxMap_app, boxMap_app]
    rfl

/-- Values at pulled back families of points are pulled back values, naturally in paths. -/
def pullIso (f : I → J) :
    FundamentalGroupoid.map (DiscBox.reindexMap M f) ⋙ (T.localSystem I).functor ≅
      (T.localSystem J).functor ⋙
        (Functor.whiskeringLeft _ _ E).obj (restrict (groupFunctorPiMap G f)) :=
  LocalSystemExtension.mapIso DiscBox.isDownDirectedCover' (T.pullDiagramIso f)
    ((T.localSystem I).comap (DiscBox.reindexMap M f) (DiscBox.reindex f)
      (fun _ _ hx => DiscBox.mem_box_reindex f hx))
    ((T.localSystem J).postcomp _)

/-- The comparison at one family of points. -/
def pullAt (f : I → J) (x : J → M) :
    T.stalkAt (x ∘ f) ≅ restrict (groupFunctorPiMap G f) ⋙ T.stalkAt x :=
  (T.pullIso f).app ⟨x⟩

/-- On germs the comparison with a pulled back family is the identity. -/
theorem germ_pullAt (f : I → J) (b : DiscBox n M J) (x : J → M) (hx : x ∈ b.box)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    ((T.localSystem I).germ (DiscBox.reindex f b) (x ∘ f)
        (DiscBox.mem_box_reindex f hx)).hom.app W ≫ (T.pullAt f x).hom.app W =
      ((T.localSystem J).germ b x hx).hom.app ((restrict (groupFunctorPiMap G f)).obj W) := by
  have e := NatTrans.congr_app (LocalSystemExtension.germ_mapHom DiscBox.isDownDirectedCover'
    (T.pullDiagramIso f).hom
    ((T.localSystem I).comap (DiscBox.reindexMap M f) (DiscBox.reindex f)
      (fun _ _ hx => DiscBox.mem_box_reindex f hx))
    ((T.localSystem J).postcomp _) b x hx) W
  exact e.trans (Category.id_comp _)

/-- Pulling back twice is pulling back along the composite. -/
theorem pullAt_comp {P : Type u} [Finite P] (f : I → J) (g : J → P) (x : P → M)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    (T.pullAt (g ∘ f) x).hom.app W = (T.pullAt f (x ∘ g)).hom.app W ≫
      (T.pullAt g x).hom.app ((restrict (groupFunctorPiMap G f)).obj W) := by
  obtain ⟨b, hb⟩ := (DiscBox.isDownDirectedCover' (n := n) (M := M) (I := P)).covers x
  refine (cancel_epi (((T.localSystem I).germ (DiscBox.reindex (g ∘ f) b) (x ∘ g ∘ f)
    (DiscBox.mem_box_reindex (g ∘ f) hb)).hom.app W)).1 ?_
  refine (T.germ_pullAt (g ∘ f) b x hb W).trans ?_
  refine ((congrArg (· ≫ _) (T.germ_pullAt f (DiscBox.reindex g b) (x ∘ g)
    (DiscBox.mem_box_reindex g hb) W)).trans
      (T.germ_pullAt g b x hb _)).symm.trans ?_
  exact Category.assoc _ _ _

variable (x₀ : M)

/-- The functor of a system of discs at the base point. -/
def baseFunctor : AlgebraicRep G ⥤ E :=
  restrict (powerEval G PUnit PUnit.unit) ⋙ T.stalkAt (fun _ : PUnit.{u + 1} => x₀)

/-- The value at a constant family is the diagonal restriction followed by the base functor. -/
def baseIso (I : Type u) [Finite I] :
    T.stalkAt (fun _ : I => x₀) ≅ restrict (powerDiag G I) ⋙ T.baseFunctor x₀ :=
  T.pullAt (fun _ : I => PUnit.unit) fun _ => x₀

/-- The comparisons at the base point respect maps of index types. -/
theorem baseIso_pullAt (f : I → J) (W : AlgebraicRep (groupFunctorPi k G I)) :
    (T.baseIso x₀ I).hom.app W = (T.pullAt f fun _ : J => x₀).hom.app W ≫
      (T.baseIso x₀ J).hom.app ((restrict (groupFunctorPiMap G f)).obj W) :=
  T.pullAt_comp f (fun _ : J => PUnit.unit) (fun _ => x₀) W

end DiscSystem

/-- The class of a family of paths, as a path class of families of points. -/
def familyPath {a b : I → M} (γ : ∀ i, FundamentalGroupoid.mk (a i) ⟶
    FundamentalGroupoid.mk (b i)) :
    FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b :=
  Path.Homotopic.pi γ

/-- Families of paths compose coordinatewise. -/
theorem familyPath_comp {a b c : I → M}
    (γ : ∀ i, FundamentalGroupoid.mk (a i) ⟶ FundamentalGroupoid.mk (b i))
    (δ : ∀ i, FundamentalGroupoid.mk (b i) ⟶ FundamentalGroupoid.mk (c i)) :
    familyPath γ ≫ familyPath δ = familyPath fun i => γ i ≫ δ i :=
  Path.Homotopic.comp_pi_eq_pi_comp γ δ

/-- A family of constant paths is the constant path. -/
theorem familyPath_id (a : I → M) :
    familyPath (fun i => 𝟙 (FundamentalGroupoid.mk (a i))) = 𝟙 (FundamentalGroupoid.mk a) :=
  Path.Homotopic.pi_proj (Path.Homotopic.Quotient.mk (Path.refl a))

/-- A map of index types reindexes a family of paths. -/
theorem map_familyPath (f : I → J) {a b : J → M}
    (γ : ∀ i, FundamentalGroupoid.mk (a i) ⟶ FundamentalGroupoid.mk (b i)) :
    (FundamentalGroupoid.map (DiscBox.reindexMap M f)).map (familyPath γ) =
      familyPath fun i => γ (f i) :=
  map_pi_reindex f γ

/-- A family of loops at one point, as an automorphism of the constant family. -/
def familyLoop (x₀ : M) : (I → FundamentalGroup M x₀) →*
    Aut (FundamentalGroupoid.mk (fun _ : I => x₀)) where
  toFun γ := asIso (familyPath γ)
  map_one' := Iso.ext (familyPath_id _)
  map_mul' γ δ := Iso.ext (familyPath_comp δ γ).symm

namespace DiscSystem

variable [Finite I] [Finite J] (x₀ : M)

/-- The monodromy of a system of discs. -/
def monodromy : RepMonodromy (FundamentalGroup M x₀) (T.baseFunctor x₀) where
  hom I _ := (T.baseIso x₀ I).conjAut.toMonoidHom.comp
    ((Functor.mapAut _ (T.localSystem I).functor).comp (familyLoop x₀))
  hom_comp {I J} _ _ f δ W := by
    show (T.baseIso x₀ I).inv.app W ≫
        ((T.localSystem I).functor.map (familyPath (δ ∘ f))).app W ≫
          (T.baseIso x₀ I).hom.app W =
      (T.baseIso x₀ J).inv.app ((restrict (groupFunctorPiMap G f)).obj W) ≫
        ((T.localSystem J).functor.map (familyPath δ)).app
          ((restrict (groupFunctorPiMap G f)).obj W) ≫
        (T.baseIso x₀ J).hom.app ((restrict (groupFunctorPiMap G f)).obj W)
    refine (cancel_epi ((T.baseIso x₀ I).hom.app W)).1 ?_
    refine ((T.baseIso x₀ I).hom_inv_id_app_assoc W _).trans ?_
    refine (congrArg (_ ≫ ·) (T.baseIso_pullAt x₀ f W)).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (T.baseIso_pullAt x₀ f W)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      ((T.baseIso x₀ J).hom_inv_id_app_assoc _ _)).symm
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ _) ?_
    have e := NatTrans.congr_app ((T.pullIso f).hom.naturality (familyPath δ)) W
    refine Eq.trans ?_ e
    exact congrArg (· ≫ _)
      (NatTrans.congr_app (congrArg (T.localSystem I).functor.map (map_familyPath f δ)) W).symm

end DiscSystem

namespace DiscSystem

variable {T} {T' : DiscSystem G n M E}

/-- Maps of the functors of two systems of discs which commute with their isomorphisms. -/
def Compatible (m : ∀ U, T.app U ⟶ T'.app U) : Prop :=
  ∀ ⦃U V : DiscOpens n M⦄ (h : U ≤ V) (W : AlgebraicRep (groupFunctorPi k G U.components)),
    (m V).app ((discRestrict G n M h).obj W) ≫ (T'.iso h).hom.app W =
      (T.iso h).hom.app W ≫ (m U).app W

variable {m : ∀ U, T.app U ⟶ T'.app U}

/-- Compatible maps of systems of discs give maps of their values at boxes. -/
def boxNatTrans (hm : Compatible m) (I : Type u) : T.boxFunctor I ⟶ T'.boxFunctor I where
  app b := Functor.whiskerLeft (restrict (groupFunctorPiMap G b.index)) (m b.disc)
  naturality {a b} h := by
    ext W
    obtain ⟨U, p⟩ := a
    obtain ⟨V, q⟩ := b
    obtain ⟨hUV', e⟩ := leOfHom h
    have hUV : U ≤ V := hUV'
    change DiscOpens.componentsMap hUV ∘ p = q at e
    subst e
    show (T.boxMap (leOfHom h)).app W ≫ (m V).app _ =
      (m U).app _ ≫ (T'.boxMap (leOfHom h)).app W
    rw [boxMap_app, boxMap_app]
    refine (cancel_epi ((T.iso hUV).hom.app ((restrict (groupFunctorPiMap G p)).obj W))).1 ?_
    refine Eq.trans ?_ ((congrArg (· ≫ _) (hm hUV _)).trans (Category.assoc _ _ _))
    refine (congrArg (_ ≫ ·) (congrArg (· ≫ _) (Category.comp_id _))).trans ?_
    refine ((T.iso hUV).hom_inv_id_app_assoc _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))).symm
    exact ((congrArg ((m V).app _ ≫ ·) ((T'.iso hUV).hom_inv_id_app
        ((restrict (groupFunctorPiMap G p)).obj W))).trans (Category.comp_id _)).symm

variable [Finite I] [Finite J]

/-- The map of values at families of points given by compatible maps. -/
def stalkMap (hm : Compatible m) (I : Type u) [Finite I] :
    (T.localSystem I).functor ⟶ (T'.localSystem I).functor :=
  LocalSystemExtension.mapHom DiscBox.isDownDirectedCover' (boxNatTrans hm I) _ _

/-- On germs the map of values is the given map. -/
theorem germ_stalkMap (hm : Compatible m) (b : DiscBox n M I) (x : I → M) (hx : x ∈ b.box)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    ((T.localSystem I).germ b x hx).hom.app W ≫ ((stalkMap hm I).app ⟨x⟩).app W =
      (m b.disc).app ((restrict (groupFunctorPiMap G b.index)).obj W) ≫
        ((T'.localSystem I).germ b x hx).hom.app W :=
  NatTrans.congr_app (LocalSystemExtension.germ_mapHom DiscBox.isDownDirectedCover'
    (boxNatTrans hm I) _ _ b x hx) W

/-- The maps of values commute with pulling back families of points. -/
theorem pullAt_stalkMap (hm : Compatible m) (f : I → J) (x : J → M)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    (T.pullAt f x).hom.app W ≫
        ((stalkMap hm J).app ⟨x⟩).app ((restrict (groupFunctorPiMap G f)).obj W) =
      ((stalkMap hm I).app ⟨x ∘ f⟩).app W ≫ (T'.pullAt f x).hom.app W := by
  obtain ⟨b, hb⟩ := (DiscBox.isDownDirectedCover' (n := n) (M := M) (I := J)).covers x
  refine (cancel_epi (((T.localSystem I).germ (DiscBox.reindex f b) (x ∘ f)
    (DiscBox.mem_box_reindex f hb)).hom.app W)).1 ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (T.germ_pullAt f b x hb W))).trans ?_
  refine (germ_stalkMap hm b x hb _).trans ?_
  refine Eq.trans ?_ (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (germ_stalkMap hm (DiscBox.reindex f b) (x ∘ f) (DiscBox.mem_box_reindex f hb) W))).trans
      (Category.assoc _ _ _)).symm
  exact congrArg ((m b.disc).app _ ≫ ·) (T'.germ_pullAt f b x hb W).symm

variable (x₀ : M)

/-- The map of base functors given by compatible maps. -/
def baseMap (hm : Compatible m) : T.baseFunctor x₀ ⟶ T'.baseFunctor x₀ :=
  Functor.whiskerLeft (restrict (powerEval G PUnit PUnit.unit))
    ((stalkMap hm PUnit.{u + 1}).app ⟨fun _ => x₀⟩)

/-- The monodromy is the transport along the loops, conjugated by the comparison at the base
point. -/
theorem monodromy_hom_app (T : DiscSystem G n M E) (γ : I → FundamentalGroup M x₀)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    ((T.monodromy x₀).hom I γ).hom.app W = (T.baseIso x₀ I).inv.app W ≫
      ((T.localSystem I).functor.map (familyPath γ)).app W ≫ (T.baseIso x₀ I).hom.app W := rfl

/-- An identity between the middle terms of two conjugates. -/
theorem cancel_mid {C : Type*} [Category C] {P' A A' X Y : C} (i : X ≅ Y) {g : P' ⟶ A}
    {a : A ⟶ A'} {b : A' ⟶ X} {c : A ⟶ X} {d : X ⟶ X} (H : a ≫ b = c ≫ d) :
    (g ≫ a) ≫ b ≫ i.hom = (g ≫ c ≫ i.hom) ≫ i.inv ≫ d ≫ i.hom := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% H]

/-- A map commuting with two endomorphisms commutes with their conjugates. -/
theorem conj_comm {C : Type*} [Category C] {A A' B B' : C} (i : A ≅ B) (i' : A' ≅ B') {t : A ⟶ A}
    {t' : A' ⟶ A'} {μ : A ⟶ A'} {e : B ⟶ B'} (hb : i.hom ≫ e = μ ≫ i'.hom)
    (he : t ≫ μ = μ ≫ t') :
    (i.inv ≫ t ≫ i.hom) ≫ e = e ≫ i'.inv ≫ t' ≫ i'.hom := by
  rw [← cancel_epi i.hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hb, reassoc_of% he, reassoc_of% hb, Iso.hom_inv_id_assoc]

/-- The map of base functors intertwines the monodromies. -/
theorem intertwines_baseMap (hm : Compatible m) :
    (T.monodromy x₀).Intertwines (T'.monodromy x₀) (baseMap x₀ hm) := by
  intro I _ γ W
  rw [monodromy_hom_app, monodromy_hom_app]
  exact conj_comm ((T.baseIso x₀ I).app W) ((T'.baseIso x₀ I).app W)
    (pullAt_stalkMap hm (fun _ : I => PUnit.unit) (fun _ => x₀) W)
    (NatTrans.congr_app ((stalkMap hm I).naturality (familyPath γ)) W)

end DiscSystem

end Canon

end
