import Canon.ClassicalLanglands.DModule.SheafHomComplex
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageModulesExact
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension
import Mathlib.Topology.UnitInterval

/-!
# Functors on complexes of homomorphisms

Let `G` and `P` be functors on sheaves of modules with maps from `G` of the extension of `P M` from
the preimage of an open `V` to the extension of `M` from `V`. Applying `G` to cochains gives a map
`f_* Hom(L, P I) ⟶ Hom(G L, I)` of complexes of sheaves, natural in `L`, and an isomorphism if the
maps are universal.

## Main results

* `ClassicalLanglands.ImageFamily.bijective_value`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits SheafOfModules LanglandsStatement
  CochainComplex

universe u

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {A B : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₁ : A ⟶ B} {ψ₁ : inverseImageRing f R.obj ⟶ B} {φ π : R ⟶ E}
  (hc₁ : ∀ U r s, φ₁.hom.app U r * ψ₁.hom.app U s = ψ₁.hom.app U s * φ₁.hom.app U r)
  (hc : ∀ U r s, φ.hom.app U r * π.hom.app U s = π.hom.app U s * φ.hom.app U r)
  (G : SheafOfModules.{u} A ⥤ SheafOfModules.{u} R)
  (P : SheafOfModules.{u} E ⥤ SheafOfModules.{u} B)

/-- Universal maps from the images of extensions from the preimages of opens to extensions from the
opens, compatible with restriction and with the second actions. -/
structure ImageFamily where
  /-- The map over an open. -/
  map (V : Opens Y) (M : SheafOfModules.{u} E) :
    G.obj ((openDirectImage ((Opens.map f).obj V)).obj
      ((SheafOfModules.restrictScalars φ₁).obj (P.obj M))) ⟶
        (openDirectImage V).obj ((SheafOfModules.restrictScalars φ).obj M)
  natural (V : Opens Y) {M M' : SheafOfModules.{u} E} (g : M ⟶ M') :
    G.map ((openDirectImage ((Opens.map f).obj V)).map
      ((SheafOfModules.restrictScalars φ₁).map (P.map g))) ≫ map V M' =
        map V M ≫ (openDirectImage V).map ((SheafOfModules.restrictScalars φ).map g)
  restrict_map {V V' : Opens Y} (i : V' ≤ V) (M : SheafOfModules.{u} E) :
    G.map ((SheafHomComplex.directImageRestrict
      (((Opens.map f).map (homOfLE i)).le : (Opens.map f).obj V' ≤ (Opens.map f).obj V)).app
        ((SheafOfModules.restrictScalars φ₁).obj (P.obj M))) ≫ map V' M =
      map V M ≫ (SheafHomComplex.directImageRestrict i).app
        ((SheafOfModules.restrictScalars φ).obj M)
  action_map (V : Opens Y) (M : SheafOfModules.{u} E) (p : R.obj.obj (op V)) :
    G.map (SheafHomComplex.actionHom hc₁ (P.obj M) ((Opens.map f).obj V) (toGerms le_rfl p)) ≫
      map V M = map V M ≫ SheafHomComplex.actionHom hc M V p
  bijective (V : Opens Y) (M : SheafOfModules.{u} E) (N : SheafOfModules.{u} A) :
    Function.Bijective fun u : N ⟶ (openDirectImage ((Opens.map f).obj V)).obj
      ((SheafOfModules.restrictScalars φ₁).obj (P.obj M)) => G.map u ≫ map V M

namespace ImageFamily

variable {hc₁ hc G P} (θ : ImageFamily hc₁ hc G P) [G.Additive] [G.PreservesZeroMorphisms]
  [P.PreservesZeroMorphisms]
  (I : CochainComplex (SheafOfModules.{u} E) ℤ) (L : CochainComplex (SheafOfModules.{u} A) ℤ)

/-- The maps of targets of cochains. -/
def target (V : Opens Y) : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (SheafHomComplex.target φ₁ ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
      ((Opens.map f).obj V)) ⟶ SheafHomComplex.target φ I V where
  f q := θ.map V (I.X q)
  comm' p q _ := (θ.natural V (I.d p q)).symm

/-- A cochain under the functor. -/
def value {n : ℤ} (V : Opens Y)
    (z : SheafHomComplex.Sections ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) L n φ₁
      ((Opens.map f).obj V)) :
    SheafHomComplex.Sections I ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) n φ V :=
  (z.map G).comp (HomComplex.Cochain.ofHom (θ.target I V)) (add_zero n)

theorem value_v {n : ℤ} (V : Opens Y)
    (z : SheafHomComplex.Sections ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) L n φ₁
      ((Opens.map f).obj V)) (p q : ℤ) (hpq : p + n = q) :
    (θ.value I L V z).v p q hpq = G.map (z.v p q hpq) ≫ θ.map V (I.X q) :=
  HomComplex.Cochain.comp_zero_cochain_v _ _ _ _ _

theorem value_add {n : ℤ} (V : Opens Y)
    (z z' : SheafHomComplex.Sections ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) L n φ₁
      ((Opens.map f).obj V)) :
    θ.value I L V (z + z') = θ.value I L V z + θ.value I L V z' :=
  HomComplex.Cochain.ext _ _ fun p q hpq => by
    rw [HomComplex.Cochain.add_v, value_v, value_v, value_v, HomComplex.Cochain.add_v]
    exact (congrArg (· ≫ _) G.map_add).trans (Preadditive.add_comp _ _ _ _ _ _)

theorem value_restrict {n : ℤ} {V V' : Opens Y} (i : V' ≤ V)
    (z : SheafHomComplex.Sections ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) L n φ₁
      ((Opens.map f).obj V)) :
    θ.value I L V' (SheafHomComplex.restrictCochain _ L n
        (((Opens.map f).map (homOfLE i)).le : (Opens.map f).obj V' ≤ (Opens.map f).obj V) z) =
      SheafHomComplex.restrictCochain _ _ n i (θ.value I L V z) :=
  HomComplex.Cochain.ext _ _ fun p q hpq => by
    rw [SheafHomComplex.restrictCochain_v, value_v, value_v, SheafHomComplex.restrictCochain_v]
    exact (congrArg (· ≫ _) (G.map_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (θ.restrict_map i (I.X q))).trans (Category.assoc _ _ _).symm))

theorem value_action {n : ℤ} (V : Opens Y) (p : R.obj.obj (op V))
    (z : SheafHomComplex.Sections ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) L n φ₁
      ((Opens.map f).obj V)) :
    θ.value I L V (z.comp (HomComplex.Cochain.ofHom (SheafHomComplex.targetAction hc₁ _
        ((Opens.map f).obj V) (toGerms le_rfl p))) (add_zero n)) =
      (θ.value I L V z).comp (HomComplex.Cochain.ofHom
        (SheafHomComplex.targetAction hc I V p)) (add_zero n) :=
  HomComplex.Cochain.ext _ _ fun i j hij => by
    rw [HomComplex.Cochain.comp_zero_cochain_v, value_v, value_v,
      HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHom_v,
      HomComplex.Cochain.ofHom_v]
    exact (congrArg (· ≫ _) (G.map_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (θ.action_map V (I.X j) p)).trans (Category.assoc _ _ _).symm))

/-- The functor on cochains, in one degree. -/
def cochain (n : ℤ) :
    (inverseImagePushforward f R).obj (SheafHomComplex.cochainSheaf hc₁
        ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) L n) ⟶
      SheafHomComplex.cochainSheaf hc I
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) n :=
  homOfApp
    (fun V => AddMonoidHom.mk' (fun z : SheafHomComplex.Sections _ L n φ₁ ((Opens.map f).obj V) =>
      θ.value I L V z) (θ.value_add I L V))
    (fun i z => θ.value_restrict I L i z)
    fun V p z => θ.value_action I L V p z

/-- The functor on cochains is a map of complexes. -/
theorem exists_complexHom : ∃ g :
    ((inverseImagePushforward f R).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (SheafHomComplex.complex hc₁ ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) L) ⟶
      SheafHomComplex.complex hc I ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L),
    ∀ n, g.f n = θ.cochain I L n :=
  ⟨{  f := fun n => θ.cochain I L n
      comm' := fun n m _ => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V =>
        ModuleCat.hom_ext (LinearMap.ext fun
          z : SheafHomComplex.Sections _ L n φ₁ ((Opens.map f).obj V.unop) =>
            (HomComplex.δ_comp_ofHom (z.map G) (θ.target I V.unop) m).trans
              (congrArg (fun c => HomComplex.Cochain.comp c
                (HomComplex.Cochain.ofHom (θ.target I V.unop)) (add_zero m))
                (HomComplex.δ_map (n := n) (m := m) (z := z) G)))) }, fun _ => rfl⟩

variable {L} in
theorem value_precomp {L' : CochainComplex (SheafOfModules.{u} A) ℤ} (g : L ⟶ L')
    {n : ℤ} (V : Opens Y) (z : SheafHomComplex.Sections
      ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) L' n φ₁ ((Opens.map f).obj V)) :
    θ.value I L V ((HomComplex.Cochain.ofHom g).comp z (zero_add n)) =
      (HomComplex.Cochain.ofHom ((G.mapHomologicalComplex _).map g)).comp
        (θ.value I L' V z) (zero_add n) :=
  HomComplex.Cochain.ext _ _ fun p q hpq => by
    rw [value_v, HomComplex.Cochain.zero_cochain_comp_v,
      HomComplex.Cochain.zero_cochain_comp_v, value_v, HomComplex.Cochain.ofHom_v,
      HomComplex.Cochain.ofHom_v]
    exact (congrArg (· ≫ _) (G.map_comp _ _)).trans (Category.assoc _ _ _)

/-- **The functor on cochains is natural in the source.** -/
theorem exists_natTrans_app_f_eq : ∃ η :
    SheafHomComplex.functor hc₁ ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⋙
        (inverseImagePushforward f R).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).op ⋙ SheafHomComplex.functor hc I,
    ∀ L n, (η.app L).f n = θ.cochain I L.unop n := by
  choose g hg using θ.exists_complexHom I
  exact ⟨{  app := fun L => g L.unop
            naturality := fun {L L'} a => HomologicalComplex.hom_ext _ _ fun n =>
              (congrArg (_ ≫ ·) (hg L'.unop n)).trans (Eq.trans (b := θ.cochain I L.unop n ≫
                (((G.mapHomologicalComplex (ComplexShape.up ℤ)).op ⋙
                  SheafHomComplex.functor hc I).map a).f n) (SheafOfModules.hom_ext
                (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext (LinearMap.ext fun
                  z : SheafHomComplex.Sections _ L.unop n φ₁ ((Opens.map f).obj V.unop) =>
                    θ.value_precomp I a.unop V.unop z)))
                (congrArg (· ≫ _) (hg L.unop n)).symm) }, fun L n => hg L.unop n⟩

theorem bijective_value {n : ℤ} (V : Opens Y) : Function.Bijective fun z :
    SheafHomComplex.Sections ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) L n φ₁
      ((Opens.map f).obj V) => θ.value I L V z := by
  refine ⟨fun z z' hz => HomComplex.Cochain.ext _ _ fun p q hpq =>
    (θ.bijective V (I.X q) (L.X p)).1 ?_, fun y => ?_⟩
  · exact (θ.value_v I L V z p q hpq).symm.trans
      ((congrArg (fun w => HomComplex.Cochain.v w p q hpq) hz).trans (θ.value_v I L V z' p q hpq))
  · refine ⟨HomComplex.Cochain.mk fun p q hpq =>
      ((θ.bijective V (I.X q) (L.X p)).2 (y.v p q hpq)).choose,
      HomComplex.Cochain.ext _ _ fun p q hpq => (θ.value_v I L V _ p q hpq).trans ?_⟩
    exact (congrArg (fun w => G.map w ≫ θ.map V (I.X q)) (HomComplex.Cochain.mk_v _ p q hpq)).trans
      ((θ.bijective V (I.X q) (L.X p)).2 (y.v p q hpq)).choose_spec

end ImageFamily

end SatakePackage.ClassicalLanglands

end
