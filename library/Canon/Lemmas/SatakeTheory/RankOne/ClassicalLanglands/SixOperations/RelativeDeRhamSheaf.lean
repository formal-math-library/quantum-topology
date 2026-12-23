import Canon.Lemmas.LanglandsStatement.Semipurity.FreeOnOpen
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RelativeDeRhamModule

/-!
# The quotients of the free sheaf on an open by commuting sections on the right

For commuting sections `a` of a sheaf of rings `R` over an open `U` whose right multiplications
form a regular sequence locally, the sheaves `R_U / ∑_{l<j} R_U a_l` on
the whole space, zero outside `U`, form a regular tower starting at the free sheaf on `U`, so that
its Yoneda extensions compute the groups `Ext(R_U / ∑ R_U a_l, M)`. For the relative derivations
of a product this is the transfer module of the projection over an affine open.

## Main definitions

* `SheafRightQuotient.quot`: the sheaves; `SheafRightQuotient.tower`: the tower.
* `SheafRightQuotient.freeOnIso`: the first is the free sheaf on `U`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace SatakeTheory.RankOne.ClassicalLanglands.SixOperations.SheafRightQuotient

open _root_.ClassicalLanglands.SixOperations
open SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RightQuotient

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {U : Opens X}
  {d : ℕ} (a : Fin d → R.obj.obj (op U))

/-- Restriction in the sheaf of rings. -/
abbrev resRing {V W : Opens X} (h : W ≤ V) : R.obj.obj (op V) →+* R.obj.obj (op W) :=
  (R.obj.map (homOfLE h).op).hom

theorem resRing_resRing {V W W' : Opens X} (h : W ≤ V) (h' : W' ≤ W) (r : R.obj.obj (op V)) :
    resRing R h' (resRing R h r) = resRing R (h'.trans h) r :=
  (ConcreteCategory.congr_hom (R.obj.map_comp (homOfLE h).op (homOfLE h').op) r).symm

/-- The elements on a smaller open. -/
abbrev resElts {V : Opens X} (h : V ≤ U) : Fin d → R.obj.obj (op V) := fun l => resRing R h (a l)

/-- Restriction as a semilinear map. -/
def resLinear {V W : Opens X} (h : W ≤ V) :
    R.obj.obj (op V) →ₛₗ[resRing R h] R.obj.obj (op W) where
  toFun := resRing R h
  map_add' := map_add _
  map_smul' := map_mul (resRing R h)

theorem leftIdeal_le_comap (j : ℕ) {V W : Opens X} (hV : V ≤ U) (h : W ≤ V) :
    leftIdeal (resElts R a hV) j ≤
      (leftIdeal (resElts R a (h.trans hV)) j).comap (resLinear R h) :=
  Submodule.span_le.2 fun _ ⟨l, hl, hx⟩ =>
    Submodule.subset_span ⟨l, hl, hx ▸ (resRing_resRing R hV h (a l)).symm⟩

/-- Restriction between the quotients. -/
def quotRes (j : ℕ) {V W : Opens X} (hV : V ≤ U) (h : W ≤ V) :
    (R.obj.obj (op V) ⧸ leftIdeal (resElts R a hV) j) →ₛₗ[resRing R h]
      (R.obj.obj (op W) ⧸ leftIdeal (resElts R a (h.trans hV)) j) :=
  Submodule.mapQ _ _ (resLinear R h) (leftIdeal_le_comap R a j hV h)

theorem quotRes_quotRes (j : ℕ) {V W W' : Opens X} (hV : V ≤ U) (h : W ≤ V) (h' : W' ≤ W)
    (x : R.obj.obj (op V) ⧸ leftIdeal (resElts R a hV) j) :
    quotRes R a j (h.trans hV) h' (quotRes R a j hV h x) = quotRes R a j hV (h'.trans h) x :=
  Submodule.Quotient.induction_on _ x fun r =>
    congrArg Submodule.Quotient.mk (resRing_resRing R h h' r)

/-- The sections over `V`: the quotient of `R(V)` for `V ≤ U`, zero otherwise. -/
abbrev Piece (j : ℕ) (V : Opens X) : Type u :=
  ∀ h : PLift (V ≤ U), R.obj.obj (op V) ⧸ leftIdeal (resElts R a h.down) j

open Classical in
/-- Restriction of sections. -/
def pieceRes (j : ℕ) {V W : Opens X} (hWV : W ≤ V) : Piece R a j V →+ Piece R a j W :=
  AddMonoidHom.mk' (fun f _ => if h : V ≤ U then quotRes R a j h hWV (f ⟨h⟩) else 0) fun f g =>
    funext fun _ => by
      simp only [Pi.add_apply]
      split_ifs with h
      · exact map_add _ _ _
      · exact (add_zero _).symm

theorem pieceRes_apply (j : ℕ) {V W : Opens X} (hWV : W ≤ V) (hV : V ≤ U) (f : Piece R a j V)
    (h : PLift (W ≤ U)) : pieceRes R a j hWV f h = quotRes R a j hV hWV (f ⟨hV⟩) :=
  dif_pos hV

theorem pieceRes_apply_of_not (j : ℕ) {V W : Opens X} (hWV : W ≤ V) (hV : ¬V ≤ U)
    (f : Piece R a j V) : pieceRes R a j hWV f = 0 :=
  funext fun _ => dif_neg hV

/-- The abelian presheaf of sections. -/
def piecePresheaf (j : ℕ) : (Opens X)ᵒᵖ ⥤ Ab.{u} where
  obj V := AddCommGrpCat.of (Piece R a j V.unop)
  map i := AddCommGrpCat.ofHom (pieceRes R a j i.unop.le)
  map_id V := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun f => funext fun h => by
    change pieceRes R a j le_rfl f h = f h
    rw [pieceRes_apply R a j le_rfl h.down]
    refine Submodule.Quotient.induction_on _ (f h) fun r => congrArg Submodule.Quotient.mk ?_
    exact ConcreteCategory.congr_hom (R.obj.map_id V) r
  map_comp {V W W'} i i' := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun f => funext fun h => by
    change pieceRes R a j (i'.unop.le.trans i.unop.le) f h =
      pieceRes R a j i'.unop.le (pieceRes R a j i.unop.le f) h
    by_cases hV : V.unop ≤ U
    · rw [pieceRes_apply R a j _ hV, pieceRes_apply R a j _ (i.unop.le.trans hV),
        pieceRes_apply R a j _ hV, quotRes_quotRes]
    · rw [pieceRes_apply_of_not R a j _ hV f, pieceRes_apply_of_not R a j _ hV f, map_zero]

instance (j : ℕ) (V : (Opens X)ᵒᵖ) : Module (R.obj.obj V) ((piecePresheaf R a j).obj V) :=
  inferInstanceAs (Module (R.obj.obj (op V.unop)) (Piece R a j V.unop))

theorem pieceRes_smul (j : ℕ) {V W : Opens X} (hWV : W ≤ V) (r : R.obj.obj (op V))
    (f : Piece R a j V) :
    pieceRes R a j hWV (r • f) = resRing R hWV r • pieceRes R a j hWV f := funext fun h => by
  rw [Pi.smul_apply]
  by_cases hV : V ≤ U
  · rw [pieceRes_apply R a j _ hV, pieceRes_apply R a j _ hV, Pi.smul_apply]
    exact LinearMap.map_smulₛₗ _ r _
  · rw [pieceRes_apply_of_not R a j _ hV, pieceRes_apply_of_not R a j _ hV]
    exact (smul_zero _).symm

/-- The presheaf of modules. -/
def piece (j : ℕ) : PresheafOfModules.{u} R.obj :=
  PresheafOfModules.ofPresheaf (piecePresheaf R a j) fun _ _ i => pieceRes_smul R a j i.unop.le

section Hom

variable {j j' : ℕ}
  (φ : ∀ {V : Opens X} (h : V ≤ U), (R.obj.obj (op V) ⧸ leftIdeal (resElts R a h) j) →ₗ[
    R.obj.obj (op V)] (R.obj.obj (op V) ⧸ leftIdeal (resElts R a h) j'))
  (hφ : ∀ {V W : Opens X} (hV : V ≤ U) (h : W ≤ V) x,
    φ (h.trans hV) (quotRes R a j hV h x) = quotRes R a j' hV h (φ hV x))

/-- Maps given on each quotient, on the sections over an open. -/
def pieceHomApp (V : Opens X) : Piece R a j V →ₗ[R.obj.obj (op V)] Piece R a j' V :=
  LinearMap.pi fun h => (φ h.down).comp (LinearMap.proj h)

include hφ in
theorem pieceHomApp_res {V W : Opens X} (hWV : W ≤ V) (f : Piece R a j V) :
    pieceHomApp R a φ W (pieceRes R a j hWV f) =
      pieceRes R a j' hWV (pieceHomApp R a φ V f) := funext fun h => by
  change φ h.down (pieceRes R a j hWV f h) = pieceRes R a j' hWV _ h
  by_cases hV : V ≤ U
  · rw [pieceRes_apply R a j _ hV, pieceRes_apply R a j' _ hV]
    exact hφ hV _ _
  · rw [pieceRes_apply_of_not R a j _ hV, pieceRes_apply_of_not R a j' _ hV]
    exact map_zero _

/-- A map of the presheaves given on each quotient, compatibly with restriction. -/
def pieceHom : piece R a j ⟶ piece R a j' :=
  PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (pieceHomApp R a φ V.unop).toAddMonoidHom
      naturality := fun _ _ i => AddCommGrpCat.hom_ext <| AddMonoidHom.ext <|
        pieceHomApp_res R a φ hφ i.unop.le }
    fun V => (pieceHomApp R a φ V.unop).map_smul

end Hom

variable (hc : ∀ i i', Commute (a i) (a i'))

include hc in
theorem commute_resElts {V : Opens X} (h : V ≤ U) (i i' : Fin d) :
    Commute (resElts R a h i) (resElts R a h i') :=
  (hc i i').map (resRing R h)

/-- Right multiplication by one of the elements. -/
def pieceEndo (i : Fin d) (j : ℕ) : piece R a j ⟶ piece R a j :=
  pieceHom R a (fun h => mulRight (resElts R a h) (commute_resElts R a hc h) i j)
    fun hV h x => Submodule.Quotient.induction_on _ x fun r => congrArg Submodule.Quotient.mk <| by
      change resRing R h r * resRing R (h.trans hV) (a i) = resRing R h (r * resRing R hV (a i))
      rw [map_mul, resRing_resRing]

/-- The quotient map. -/
def pieceProj (j : ℕ) : piece R a j ⟶ piece R a (j + 1) :=
  pieceHom R a (fun h => Submodule.factor (leftIdeal_mono (resElts R a h) j.le_succ))
    fun _ _ x => Submodule.Quotient.induction_on _ x fun _ => rfl

theorem pieceEndo_proj_self (i : Fin d) : pieceEndo R a hc i i ≫ pieceProj R a i = 0 :=
  PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun f => funext fun h =>
    (exact_mulRight_factor _ (commute_resElts R a hc h.down) i _).2 ⟨f h, rfl⟩

theorem pieceEndo_proj (i : Fin d) (j : ℕ) :
    pieceEndo R a hc i j ≫ pieceProj R a j = pieceProj R a j ≫ pieceEndo R a hc i (j + 1) :=
  PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun f => funext fun h =>
    mulRight_factor _ (commute_resElts R a hc h.down) i j (f h)

theorem pieceEndo_comm (i i' : Fin d) (j : ℕ) :
    pieceEndo R a hc i j ≫ pieceEndo R a hc i' j = pieceEndo R a hc i' j ≫ pieceEndo R a hc i j :=
  PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun f => funext fun h => by
    exact mulRight_comm _ (commute_resElts R a hc h.down) i' i j (f h)

theorem exact_pieceEndo_app (i : Fin d) (V : (Opens X)ᵒᵖ) :
    Function.Exact ((pieceEndo R a hc i i).app V).hom ((pieceProj R a i).app V).hom := fun f => by
  refine ⟨fun hf => ?_, ?_⟩
  · choose g hg using fun h : PLift (V.unop ≤ U) =>
      (exact_mulRight_factor _ (commute_resElts R a hc h.down) i (f h)).1 (congrFun hf h)
    exact ⟨g, funext hg⟩
  · rintro ⟨g, rfl⟩
    exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.1 (congrArg (fun φ => φ.app V)
      (pieceEndo_proj_self R a hc i))) g

theorem surjective_pieceProj_app (j : ℕ) (V : (Opens X)ᵒᵖ) :
    Function.Surjective ((pieceProj R a j).app V).hom := fun f => by
  choose g hg using fun h : PLift (V.unop ≤ U) => surjective_factor (resElts R a h.down) j (f h)
  exact ⟨g, funext hg⟩

section Cokernel

variable {R} {P Q L N : PresheafOfModules.{u} R.obj} (f : P ⟶ Q) (g : Q ⟶ L)
  (hex : ∀ V, Function.Exact (f.app V).hom (g.app V).hom)
  (hsurj : ∀ V, Function.Surjective (g.app V).hom) (k : Q ⟶ N) (hk : f ≫ k = 0)

/-- The factorisation through a pointwise cokernel, over an open. -/
def descApp (V : (Opens X)ᵒᵖ) : L.obj V →ₗ[R.obj.obj V] N.obj V :=
  (LinearMap.ker (g.app V).hom).liftQ (k.app V).hom (fun x hx => by
    obtain ⟨y, rfl⟩ := (hex V x).1 hx
    exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.1 (congrArg (fun φ => φ.app V) hk)) y) ∘ₗ
  ((g.app V).hom.quotKerEquivOfSurjective (hsurj V)).symm.toLinearMap

theorem descApp_apply (V : (Opens X)ᵒᵖ) (x : Q.obj V) :
    descApp f g hex hsurj k hk V ((g.app V).hom x) = (k.app V).hom x := by
  simp [descApp]

/-- A map that is pointwise a cokernel is a cokernel. -/
def isCokernelOfApp (w : f ≫ g = 0) : IsColimit (CokernelCofork.ofπ g w) :=
  CokernelCofork.IsColimit.ofπ g w
    (fun {N} k hk => PresheafOfModules.homMk
      { app := fun V => AddCommGrpCat.ofHom (descApp f g hex hsurj k hk V).toAddMonoidHom
        naturality := fun V W e => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => by
          obtain ⟨x, rfl⟩ := hsurj V x
          exact ((congrArg (descApp f g hex hsurj k hk W)
            (PresheafOfModules.naturality_apply g e x).symm).trans
              (descApp_apply f g hex hsurj k hk W _)).trans
            ((PresheafOfModules.naturality_apply k e x).trans
              (congrArg (N.map e).hom (descApp_apply f g hex hsurj k hk V x).symm)) }
      fun V => (descApp f g hex hsurj k hk V).map_smul)
    (fun {N} k hk => PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <|
      LinearMap.ext fun x => descApp_apply f g hex hsurj k hk V x)
    (fun {N} k hk m hm => PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <|
      LinearMap.ext fun x => by
        obtain ⟨x, rfl⟩ := hsurj V x
        exact (DFunLike.congr_fun (ModuleCat.hom_ext_iff.1 (congrArg (fun φ => φ.app V)
          hm)) x).trans
          (descApp_apply f g hex hsurj k hk V x).symm)

end Cokernel

/-- The quotient map is a cokernel of the multiplication. -/
def isCokernelPieceProj (i : Fin d) :
    IsColimit (CokernelCofork.ofπ (pieceProj R a i) (pieceEndo_proj_self R a hc i)) :=
  isCokernelOfApp _ _ (exact_pieceEndo_app R a hc i) (surjective_pieceProj_app R a i) _

/-- Right multiplication by each section is injective modulo the previous ones, up to
localisation: a section whose product lies in their left ideal lies in it near every point. -/
def IsLocallyRightRegular : Prop :=
  ∀ (i : Fin d) ⦃V : Opens X⦄ (hV : V ≤ U) (r : R.obj.obj (op V)),
    r * resElts R a hV i ∈ leftIdeal (resElts R a hV) i → ∀ x ∈ V,
      ∃ (W : Opens X) (h : W ≤ V), x ∈ W ∧
        resRing R h r ∈ leftIdeal (resElts R a (h.trans hV)) i

variable {a} (hreg : IsLocallyRightRegular R a)

include hreg in
theorem exists_pieceRes_eq_of_mulRight {V : Opens X} (i : Fin d) (hV : V ≤ U)
    (f g : Piece R a i V)
    (hfg : ((pieceEndo R a hc i i).app (op V)).hom f = ((pieceEndo R a hc i i).app (op V)).hom g)
    (x : X) (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧ pieceRes R a i hWV f = pieceRes R a i hWV g := by
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (f ⟨hV⟩ - g ⟨hV⟩)
  have h₀ : mulRight _ (commute_resElts R a hc hV) i i (f ⟨hV⟩ - g ⟨hV⟩) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrFun hfg ⟨hV⟩
  rw [← hr] at h₀
  obtain ⟨W, hWV, hxW, hW⟩ := hreg i hV r ((Submodule.Quotient.mk_eq_zero _).1 h₀) x hx
  refine ⟨W, hWV, hxW, funext fun h => ?_⟩
  rw [pieceRes_apply R a i hWV hV, pieceRes_apply R a i hWV hV, ← sub_eq_zero, ← map_sub, ← hr]
  exact (Submodule.Quotient.mk_eq_zero _).2 hW

include hc hreg in
theorem isLocallyInjective_pieceEndo (i : Fin d) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf R.obj).map (pieceEndo R a hc i i)) where
  equalizerSieve_mem {V} f g hfg x hx := by
    by_cases hV : V.unop ≤ U
    · obtain ⟨W, hWV, hxW, h⟩ := exists_pieceRes_eq_of_mulRight R hc hreg i hV f g hfg x hx
      exact ⟨W, homOfLE hWV, h, hxW⟩
    · have hfg : f = g := @Subsingleton.elim _
        (⟨fun p q => funext fun h => absurd h.down hV⟩ : Subsingleton (Piece R a i V.unop)) f g
      exact ⟨V.unop, 𝟙 _, by rw [hfg]; simp, hx⟩

/-- The quotient `R_U / ∑_{l<j} R_U a_l`, extended by zero. -/
def quot (a : Fin d → R.obj.obj (op U)) (j : ℕ) : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification.{u} (𝟙 R.obj)).obj (piece R a j)

/-- The regular tower of the quotients. -/
def tower : RegularTower (SheafOfModules.{u} R) d where
  obj := quot R a
  endo i j := (PresheafOfModules.sheafification (𝟙 R.obj)).map (pieceEndo R a hc i j)
  proj j := (PresheafOfModules.sheafification (𝟙 R.obj)).map (pieceProj R a j)
  endo_proj i j := (Functor.map_comp _ _ _).symm.trans
    ((congrArg _ (pieceEndo_proj R a hc i j)).trans (Functor.map_comp _ _ _))
  endo_comm i i' j := (Functor.map_comp _ _ _).symm.trans
    ((congrArg _ (pieceEndo_comm R a hc i i' j)).trans (Functor.map_comp _ _ _))
  endo_proj_self i := (Functor.map_comp _ _ _).symm.trans
    ((congrArg _ (pieceEndo_proj_self R a hc i)).trans (Functor.map_zero _ _ _))
  shortExact i := by
    let S := ShortComplex.mk _ _ (pieceEndo_proj_self R a hc i)
    have hS : (S.map (PresheafOfModules.sheafification (𝟙 R.obj))).Exact :=
      (ShortComplex.exact_of_g_is_cokernel S (isCokernelPieceProj R a hc i)).map _
    have hepi : Epi S.g := Cofork.IsColimit.epi (isCokernelPieceProj R a hc i)
    have hmono : Mono ((SheafOfModules.toSheaf.{u} R).map
        ((PresheafOfModules.sheafification (𝟙 R.obj)).map S.f)) := by
      have := (Presheaf.isLocallyInjective_presheafToSheaf_map_iff (Opens.grothendieckTopology X)
        ((PresheafOfModules.toPresheaf R.obj).map S.f)).2
        (isLocallyInjective_pieceEndo R hc hreg i)
      exact Sheaf.mono_of_isLocallyInjective
        ((presheafToSheaf _ AddCommGrpCat).map ((PresheafOfModules.toPresheaf R.obj).map S.f))
    exact
      { exact := hS
        mono_f := (SheafOfModules.toSheaf.{u} R).mono_of_mono_map hmono
        epi_g := (PresheafOfModules.sheafification (𝟙 R.obj)).map_epi S.g }

end SatakeTheory.RankOne.ClassicalLanglands.SixOperations.SheafRightQuotient

end
