import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.Germs
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-!
# Extension of functors from algebras of finite type to all algebras

A functor on algebras of finite type over a Noetherian ring extends to a functor on all algebras
that commutes with filtered colimits: its value at `X` is the colimit over the algebras of finite
type with a map to `X`.
-/

universe u

open CategoryTheory Limits TensorProduct

namespace StatementNotions.EtaleCohomology

variable {k : Type u} [CommRing k]

/-- Algebras of finite type with a map to `X`. -/
abbrev Chart (X : CommAlgCat.{u} k) := CostructuredArrow (FGAlgCat.ι k) X

variable {X : CommAlgCat.{u} k}

/-- The chart of a homomorphism. -/
abbrev Chart.of {S : Type u} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (φ : S →ₐ[k] X) :
    Chart X :=
  CostructuredArrow.mk (Y := FGAlgCat.of k S) (CommAlgCat.ofHom φ)

/-- A homomorphism of charts. -/
abbrev Chart.homOf {N : Chart X} {S : Type u} [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    {φ : S →ₐ[k] X} (f : N.left.obj →ₐ[k] S) (h : φ.comp f = N.hom.hom) : N ⟶ of φ :=
  CostructuredArrow.homMk (ObjectProperty.homMk (CommAlgCat.ofHom f)) (by ext1; exact h)

lemma Chart.hom_comp {N N' : Chart X} (f : N ⟶ N') :
    N'.hom.hom.comp f.left.hom.hom = N.hom.hom :=
  congr_arg CommAlgCat.Hom.hom (CostructuredArrow.w f)

instance : EssentiallySmall.{u} (Chart X) :=
  .mk' (CostructuredArrow.pre (equivSmallModel _).inverse (FGAlgCat.ι k) X).asEquivalence.symm

instance : IsFiltered (Chart X) where
  nonempty := ⟨.of (Algebra.ofId k X)⟩
  cocone_objs N N' := by
    have : Algebra.FiniteType k (N.left.obj ⊗[k] N'.left.obj) :=
      .trans (S := N.left.obj) inferInstance inferInstance
    exact ⟨.of (S := N.left.obj ⊗[k] N'.left.obj)
      (Algebra.TensorProduct.lift N.hom.hom N'.hom.hom fun _ _ ↦ .all _ _),
      Chart.homOf Algebra.TensorProduct.includeLeft (by ext; simp),
      Chart.homOf Algebra.TensorProduct.includeRight (by ext; simp), trivial⟩
  cocone_maps N N' f g := by
    let I := Ideal.span (Set.range fun x ↦ f.left.hom.hom x - g.left.hom.hom x)
    have hI : I ≤ RingHom.ker N'.hom.hom := by
      rw [Ideal.span_le]
      rintro _ ⟨x, rfl⟩
      have h := DFunLike.congr_fun ((Chart.hom_comp f).trans (Chart.hom_comp g).symm) x
      exact (map_sub N'.hom.hom _ _).trans (sub_eq_zero.2 h)
    refine ⟨.of (Ideal.Quotient.liftₐ I N'.hom.hom fun a ha ↦ hI ha),
      Chart.homOf (Ideal.Quotient.mkₐ k I) (by ext; rfl), ?_⟩
    ext x
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨x, rfl⟩)

instance : HasColimitsOfShape (Chart X) AddCommGrpCat.{u} :=
  hasColimitsOfShape_of_equivalence (equivSmallModel.{u} _).symm

instance {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    [PreservesFilteredColimitsOfSize.{u, u} G] : PreservesColimitsOfShape (Chart X) G :=
  have := IsFiltered.of_equivalence (equivSmallModel.{u} (Chart X))
  preservesColimitsOfShape_of_equiv (equivSmallModel.{u} _).symm G

variable (F : FGAlgCat.{u} k ⥤ AddCommGrpCat.{u})

instance : (FGAlgCat.ι k).HasPointwiseLeftKanExtension F := fun X ↦
  inferInstanceAs (HasColimit (CostructuredArrow.proj _ X ⋙ F))

/-- The extension to all algebras of a functor on algebras of finite type. -/
noncomputable def extension : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u} :=
  (FGAlgCat.ι k).pointwiseLeftKanExtension F

/-- Two homomorphisms from an algebra of finite type to a filtered diagram of algebras that agree in
the colimit agree at a later stage. -/
lemma exists_map_comp_eq_of_isColimit {J : Type*} [Category* J] [IsFiltered J]
    [PreservesColimitsOfShape J (forget CommRingCat.{u})] {K : J ⥤ CommAlgCat.{u} k} {c : Cocone K}
    (hc : IsColimit c) {S : Type u} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] {i j : J}
    (f : S →ₐ[k] K.obj i) (g : S →ₐ[k] K.obj j)
    (h : (c.ι.app i).hom.comp f = (c.ι.app j).hom.comp g) :
    ∃ (l : J) (a : i ⟶ l) (b : j ⟶ l), (K.map a).hom.comp f = (K.map b).hom.comp g := by
  obtain ⟨l, a, b, h⟩ := RingHom.EssFiniteType.exists_comp_map_eq_of_isColimit (.of k)
    (K ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u})
    { app j := CommRingCat.ofHom (algebraMap k (K.obj j))
      naturality i j h := by
        ext x
        exact ((K.map h).hom.commutes x).symm }
    (S := .of S) (CommRingCat.ofHom (algebraMap k S))
    ((forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).mapCocone c) (isColimitOfPreserves _ hc)
    (RingHom.FiniteType.essFiniteType (RingHom.finiteType_algebraMap.2 ‹_›))
    (CommRingCat.ofHom f.toRingHom) (by ext x; exact f.commutes x)
    (CommRingCat.ofHom g.toRingHom) (by ext x; exact g.commutes x)
    (by ext x; exact DFunLike.congr_fun h x)
  exact ⟨l, a, b, AlgHom.ext fun x ↦ ConcreteCategory.congr_hom h x⟩

namespace extension

variable {F} {S : Type u} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] {X Y : Type u}
  [CommRing X] [Algebra k X] [CommRing Y] [Algebra k Y]

variable (F) in
/-- The map from a value of `F` to a value of the extension that belongs to a homomorphism from an
algebra of finite type. -/
noncomputable def mk (φ : S →ₐ[k] X) :
    F.obj (FGAlgCat.of k S) →+ (extension F).obj (.of k X) :=
  (colimit.ι (CostructuredArrow.proj _ (CommAlgCat.of k X) ⋙ F) (Chart.of φ)).hom

lemma mk_map {S' : Type u} [CommRing S'] [Algebra k S'] [Algebra.FiniteType k S'] (f : S →ₐ[k] S')
    (φ : S' →ₐ[k] X) (s : F.obj (FGAlgCat.of k S)) :
    mk F φ (F.map (FGAlgCat.ofHom f) s) = mk F (φ.comp f) s := by
  let g : Chart.of (X := .of k X) (φ.comp f) ⟶ Chart.of φ := Chart.homOf f rfl
  exact ConcreteCategory.congr_hom
    (colimit.w (CostructuredArrow.proj _ (CommAlgCat.of k X) ⋙ F) g) s

lemma map_mk (g : X →ₐ[k] Y) (φ : S →ₐ[k] X) (s : F.obj (FGAlgCat.of k S)) :
    (extension F).map (CommAlgCat.ofHom g) (mk F φ s) = mk F (g.comp φ) s := by
  have h : colimit.ι (CostructuredArrow.proj _ (CommAlgCat.of k X) ⋙ F) (Chart.of φ) ≫
      (extension F).map (CommAlgCat.ofHom g) =
    colimit.ι (CostructuredArrow.proj _ (CommAlgCat.of k Y) ⋙ F) (Chart.of (g.comp φ)) :=
    colimit.ι_desc _ _
  exact ConcreteCategory.congr_hom h s

lemma exists_mk (x : (extension F).obj (.of k X)) : ∃ (S : Type u) (_ : CommRing S)
    (_ : Algebra k S) (_ : Algebra.FiniteType k S) (φ : S →ₐ[k] X) (s : F.obj (FGAlgCat.of k S)),
    mk F φ s = x := by
  obtain ⟨N, s, hs⟩ := Concrete.colimit_exists_rep
    (CostructuredArrow.proj _ (CommAlgCat.of k X) ⋙ F) x
  exact ⟨N.left.obj, _, _, _, N.hom.hom, s, hs⟩

lemma exists_map_eq_zero {φ : S →ₐ[k] X} {s : F.obj (FGAlgCat.of k S)} (h : mk F φ s = 0) :
    ∃ (S' : Type u) (_ : CommRing S') (_ : Algebra k S') (_ : Algebra.FiniteType k S')
      (f : S →ₐ[k] S') (φ' : S' →ₐ[k] X), φ'.comp f = φ ∧ F.map (FGAlgCat.ofHom f) s = 0 := by
  obtain ⟨N, f, g, h⟩ := Concrete.colimit_exists_of_rep_eq
    (CostructuredArrow.proj _ (CommAlgCat.of k X) ⋙ F) (x := s)
    (y := (0 : F.obj (FGAlgCat.of k S))) (i := Chart.of φ) (j := Chart.of φ)
    (h.trans (map_zero _).symm)
  exact ⟨N.left.obj, _, _, _, f.left.hom.hom, N.hom.hom, Chart.hom_comp f, h.trans (map_zero _)⟩

variable {G : FGAlgCat.{u} k ⥤ AddCommGrpCat.{u}}

/-- A map from an extension is given by its values on algebras of finite type. -/
noncomputable def desc {H : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}} (α : F ⟶ FGAlgCat.ι k ⋙ H) :
    extension F ⟶ H :=
  ((FGAlgCat.ι k).pointwiseLeftKanExtension F).descOfIsLeftKanExtension
    ((FGAlgCat.ι k).pointwiseLeftKanExtensionUnit F) H α

lemma desc_mk {H : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}} (α : F ⟶ FGAlgCat.ι k ⋙ H)
    (φ : S →ₐ[k] X) (s : F.obj (FGAlgCat.of k S)) :
    (desc α).app (.of k X) (mk F φ s) =
      H.map (CommAlgCat.ofHom φ) (α.app (FGAlgCat.of k S) s) := by
  have h : colimit.ι (CostructuredArrow.proj _ (CommAlgCat.of k X) ⋙ F) (Chart.of φ) ≫
      (desc α).app (.of k X) =
    α.app (FGAlgCat.of k S) ≫ H.map (CommAlgCat.ofHom φ) := by
    rw [desc, Functor.pointwiseLeftKanExtension_desc_app]
    exact colimit.ι_desc _ _
  exact ConcreteCategory.congr_hom h s

/-- The map of extensions of a map of functors. -/
noncomputable def map (α : F ⟶ G) : extension F ⟶ extension G :=
  desc (α ≫ (FGAlgCat.ι k).pointwiseLeftKanExtensionUnit G)

lemma map_app_mk (α : F ⟶ G) (φ : S →ₐ[k] X) (s : F.obj (FGAlgCat.of k S)) :
    (map α).app (.of k X) (mk F φ s) = mk G φ (α.app (FGAlgCat.of k S) s) := by
  refine (desc_mk _ φ s).trans ?_
  exact map_mk φ (AlgHom.id k S) (α.app (FGAlgCat.of k S) s)

instance [IsNoetherianRing k] : PreservesFilteredColimits (extension F) where
  preserves_filtered_colimits J _ _ := ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨by
    have : ReflectsColimit (K ⋙ extension F) (forget AddCommGrpCat.{u}) :=
      reflectsColimit_of_reflectsIsomorphisms _ _
    refine isColimitOfReflects (forget AddCommGrpCat.{u})
      (Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) fun i x y h ↦ ?_)
    · obtain ⟨S, _, _, _, φ, s, rfl⟩ := exists_mk (X := c.pt) x
      have : Algebra.FinitePresentation k S := .of_finiteType.1 inferInstance
      obtain ⟨j, f, rfl⟩ := exists_comp_eq_of_isColimit hc φ
      exact ⟨j, mk F f s, (map_mk (c.ι.app j).hom f s).symm⟩
    · let x' : (extension F).obj (K.obj i) := x
      let y' : (extension F).obj (K.obj i) := y
      obtain ⟨S, _, _, _, φ, s, hs⟩ := exists_mk (X := K.obj i) (x' - y')
      have h0 : mk F ((c.ι.app i).hom.comp φ) s = 0 := by
        rw [← map_mk, hs]
        exact (map_sub ((extension F).map (c.ι.app i)).hom x' y').trans (sub_eq_zero.2 h)
      obtain ⟨S', _, _, _, f, φ', h1, h2⟩ := exists_map_eq_zero h0
      have : Algebra.FinitePresentation k S' := .of_finiteType.1 inferInstance
      obtain ⟨j, ψ, rfl⟩ := exists_comp_eq_of_isColimit hc φ'
      obtain ⟨l, a, b, h3⟩ := exists_map_comp_eq_of_isColimit hc φ (ψ.comp f) h1.symm
      refine ⟨l, a, sub_eq_zero.1 ((map_sub ((extension F).map (K.map a)).hom x' y').symm.trans ?_)⟩
      refine (congr_arg ((extension F).map (K.map a)) hs).symm.trans ?_
      refine (map_mk (K.map a).hom φ s).trans ?_
      rw [h3, ← AlgHom.comp_assoc, ← mk_map, h2]
      exact map_zero _⟩⟩⟩

end extension

end StatementNotions.EtaleCohomology
