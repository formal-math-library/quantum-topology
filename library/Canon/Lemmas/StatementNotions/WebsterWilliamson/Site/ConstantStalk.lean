import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf
import Canon.StatementNotions.WebsterWilliamson.Stalk

/-!
# The stalks of the constant Weil sheaves

The stalks of the constant sheaf with values in a projective system `M` of modules are `M`, and the
Frobenius isomorphisms of the stalks are the given automorphism of `M`.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R] (P : (lisseEtaleTopology S F).Point)
  (M : ModuleCat.{0} R)

/-- The germs of the constant functions at a point of a scheme. -/
def constantGermAt {X : LisseEtale S F} (x : P.fiber.obj X) :
    M ⟶ P.sheafFiber.obj ((constantSheaf S F R).obj M) :=
  ModuleCat.ofHom (LocallyConstant.constₗ R) ≫ P.toPresheafFiber X x (constantPresheaf S F M)

theorem constantGermAt_map {X Y : LisseEtale S F} (f : X ⟶ Y) (x : P.fiber.obj X) :
    constantGermAt P M (P.fiber.map f x) = constantGermAt P M x :=
  congrArg (ModuleCat.ofHom (LocallyConstant.constₗ R) ≫ ·)
    (P.toPresheafFiber_w f x (constantPresheaf S F M)).symm

theorem constantGermAt_eq {X Y : LisseEtale S F} (x : P.fiber.obj X) (y : P.fiber.obj Y) :
    constantGermAt P M x = constantGermAt P M y := by
  obtain ⟨z, f, g, -⟩ :=
    IsCofilteredOrEmpty.cone_objs (P.fiber.elementsMk X x) (P.fiber.elementsMk Y y)
  have hf : constantGermAt P M x = constantGermAt P M z.2 :=
    (congrArg _ f.2.symm).trans (constantGermAt_map P M f.1 z.2)
  exact hf.trans ((constantGermAt_map P M g.1 z.2).symm.trans (congrArg _ g.2))

/-- The germs of the constant functions. -/
def constantGerm : M ⟶ P.sheafFiber.obj ((constantSheaf S F R).obj M) :=
  constantGermAt P M (IsCofiltered.nonempty (C := P.fiber.Elements)).some.2

theorem constantGerm_eq {X : LisseEtale S F} (x : P.fiber.obj X) :
    constantGerm P M = constantGermAt P M x :=
  constantGermAt_eq ..

/-- A function is constant near every point of the site. -/
theorem exists_constant {X : LisseEtale S F} (x : P.fiber.obj X)
    (s : LocallyConstant (PrimeSpectrum X.ring) M) :
    ∃ (Y : LisseEtale S F) (f : Y ⟶ X) (y : P.fiber.obj Y) (m : M), P.fiber.map f y = x ∧
      ∀ T, s (spectrumMap f T) = m := by
  let R : Sieve X :=
    { arrows Y f := ∃ m, ∀ T, s (spectrumMap f T) = m
      downward_closed := fun ⟨m, hm⟩ g ↦ ⟨m, fun T ↦ hm (spectrumMap g T)⟩ }
  have hR : R ∈ lisseEtaleTopology S F X := fun T ↦ by
    obtain ⟨_, ⟨g, rfl⟩, hg, hg'⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show T ∈ s ⁻¹' {s T} from rfl) (s.isLocallyConstant _)
    have : Algebra.Etale X.ring (Localization.Away g) := .of_isLocalizationAway g
    have h := PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
    exact ⟨_, X.ofEtaleMap (Localization.Away g), ⟨s T, fun T' ↦ hg' (h.le ⟨T', rfl⟩)⟩,
      X.isEtale_ofEtaleMap _, h.ge hg⟩
  obtain ⟨Y, f, ⟨m, hm⟩, y, hy⟩ := P.jointly_surjective R hR x
  exact ⟨Y, f, y, m, hy, hm⟩

theorem nonempty_primeSpectrum {X : LisseEtale S F} (x : P.fiber.obj X) :
    Nonempty (PrimeSpectrum X.ring) := by
  by_contra h
  obtain ⟨Y, f, hf, -⟩ := P.jointly_surjective ⊥ (fun T ↦ (h ⟨T⟩).elim) x
  exact hf

instance : IsIso (constantGerm P M) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun m hm ↦ ?_, fun s ↦ ?_⟩
  · let x : P.fiber.Elements := IsCofiltered.nonempty.some
    have h : P.toPresheafFiber x.1 x.2 (constantPresheaf S F M) (LocallyConstant.constₗ R m) =
      P.toPresheafFiber x.1 x.2 (constantPresheaf S F M) 0 := hm.trans (map_zero _).symm
    obtain ⟨Y, f, y, -, h'⟩ := (P.toPresheafFiber_eq_iff' _ x.2 _ _).1 h
    obtain ⟨T⟩ := nonempty_primeSpectrum P y
    exact DFunLike.congr_fun (F := LocallyConstant (PrimeSpectrum Y.ring) M) h' T
  · obtain ⟨X, x, s, rfl⟩ := P.toPresheafFiber_jointly_surjective s
    obtain ⟨Y, f, y, m, rfl, h⟩ := exists_constant P M x s
    refine ⟨m, ?_⟩
    rw [constantGerm_eq P M y]
    have h' : (constantPresheaf S F M).map f.op s = LocallyConstant.constₗ R m :=
      LocallyConstant.ext h
    exact (congrArg (P.toPresheafFiber Y y (constantPresheaf S F M)) h'.symm).trans
      congr($(P.toPresheafFiber_w f y (constantPresheaf S F M)) s)

variable {M}

/-- The stalks of the constant sheaf with values in `M` are `M`. -/
def constantStalk : 𝟭 (ModuleCat.{0} R) ≅ constantSheaf S F R ⋙ P.sheafFiber :=
  let e (M : ModuleCat.{0} R) : M ≅ P.sheafFiber.obj ((constantSheaf S F R).obj M) :=
    asIso (constantGerm P M)
  NatIso.ofComponents e fun {M N} φ ↦ by
    let x := (IsCofiltered.nonempty (C := P.fiber.Elements)).some
    exact congrArg (ModuleCat.ofHom (LocallyConstant.constₗ R) ≫ ·) (P.toPresheafFiber_naturality
      ((constantSheaf S F R).map φ).hom x.1 x.2).symm

theorem constantStalk_comp_sheafFiber {P Q : (lisseEtaleTopology S F).Point} (f : P ⟶ Q) :
    (constantStalk (R := R) Q).hom ≫ Functor.whiskerLeft _ f.sheafFiber =
      (constantStalk P).hom := by
  ext M : 2
  let x := (IsCofiltered.nonempty (C := Q.fiber.Elements)).some
  have h : Q.toPresheafFiber x.1 x.2 (constantPresheaf S F M) ≫ f.presheafFiber.app _ =
      P.toPresheafFiber x.1 (f.hom.app x.1 x.2) (constantPresheaf S F M) :=
    colimit.ι_desc _ (Opposite.op x)
  exact (congrArg (ModuleCat.ofHom (LocallyConstant.constₗ R) ≫ ·) h).trans
    (constantGerm_eq P M (f.hom.app x.1 x.2)).symm

/-- The map of germs that the identification of the stalks at the image of a point under the
Frobenius map with those of the inverse image induces. -/
theorem toPresheafFiberMap_comp_sheafFiberMapIso (σ : F ≃ₐ[k] F)
    (V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) (x : P.fiber.Elements) :
    P.toPresheafFiberMap (LisseEtale.conj σ) (lisseEtaleTopology S F) V.obj x.1 x.2 ≫
      (P.sheafFiberMapIso (LisseEtale.conj σ) (lisseEtaleTopology S F) _).hom.app V =
        P.toPresheafFiber x.1 x.2 ((LisseEtale.conj σ).op ⋙ V.obj) := by
  have h : (P.sheafFiberMapIso (LisseEtale.conj σ) (lisseEtaleTopology S F) _).hom.app V =
      (P.presheafFiberMapObjIso (LisseEtale.conj σ) (lisseEtaleTopology S F) V.obj).hom := by
    have h' : P.presheafFiber.map (𝟙 ((LisseEtale.conj σ).op ⋙ V.obj)) = 𝟙 _ :=
      P.presheafFiber.map_id _
    refine Eq.trans ?_ (Category.comp_id _)
    exact congrArg (_ ≫ ·) ((Category.id_comp _).trans ((Category.comp_id _).trans h'))
  rw [h]
  exact P.toPresheafFiberMap_presheafFiberMapObjIso_hom ..

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (P : (lisseEtaleTopology S F).Point)
  {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M)

/-- The stalks of a constant Weil sheaf. -/
def constantSystemStalk : M ≅ (constantSystem S F θ).obj.a ⋙ P.sheafFiber :=
  Functor.isoWhiskerLeft M (constantStalk P)

theorem constantSystemStalk_comp_sheafFiber {P Q : (lisseEtaleTopology S F).Point} (f : P ⟶ Q) :
    (constantSystemStalk Q θ).hom ≫ Functor.whiskerLeft _ f.sheafFiber =
      (constantSystemStalk P θ).hom :=
  congrArg (Functor.whiskerLeft M) (constantStalk_comp_sheafFiber f)

theorem constantSystemStalk_comp_stalkFrobenius :
    (constantSystemStalk (frobeniusPoint P) θ).hom ≫ stalkFrobenius (constantSystem S F θ) P =
      θ.hom ≫ (constantSystemStalk P θ).hom := by
  ext m : 2
  let x := (IsCofiltered.nonempty (C := P.fiber.Elements)).some
  let V := (constantSheaf S F R).obj (M.obj m)
  let σ := (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm
  let c : M.obj m ⟶ V.obj.obj (.op ((LisseEtale.conj σ).obj x.1)) :=
    ModuleCat.ofHom (LocallyConstant.constₗ R)
  let g : (LisseEtale.conj σ).op ⋙ V.obj ⟶ V.obj := ((constantSystem S F θ).obj.str.app m).hom
  have key {A B C D E : ModuleCat.{0} R} (c : A ⟶ B) (a : B ⟶ C) (b : C ⟶ D) (d : D ⟶ E)
      (b' : B ⟶ D) (hb : a ≫ b = b') : (c ≫ a) ≫ b ≫ d = c ≫ b' ≫ d := by
    rw [Category.assoc, reassoc_of% hb]
  refine (congrArg (· ≫ _) (constantGerm_eq (frobeniusPoint P) (M.obj m) _)).trans
    ((key c _ _ _ _ (toPresheafFiberMap_comp_sheafFiberMapIso P σ V x)).trans
      ((congrArg (c ≫ ·) (P.toPresheafFiber_naturality g x.1 x.2)).trans ?_))
  exact congrArg (θ.hom.app m ≫ ·) (constantGerm_eq P (M.obj m) x.2).symm

theorem constantSystemStalk_comp_stalkFrobeniusPow :
    ∀ (n : ℕ) (P : (lisseEtaleTopology S F).Point),
      (constantSystemStalk (frobeniusPoint^[n] P) θ).hom ≫
        stalkFrobeniusPow (constantSystem S F θ) n P = (θ ^ n).hom ≫ (constantSystemStalk P θ).hom
  | 0, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 1, P => by
    refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _)
      (constantSystemStalk_comp_stalkFrobeniusPow n (frobeniusPoint P))).trans ?_)
    refine (Category.assoc ..).trans ((congrArg ((θ ^ n).hom ≫ ·)
      (constantSystemStalk_comp_stalkFrobenius P θ)).trans ((Category.assoc ..).symm.trans ?_))
    rw [pow_succ']
    rfl

end WebsterWilliamson
