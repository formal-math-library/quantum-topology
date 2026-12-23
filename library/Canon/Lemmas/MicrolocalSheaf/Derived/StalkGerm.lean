import Canon.Lemmas.MicrolocalSheaf.Derived.SheafFunctors
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Canon.Lemmas.MicrolocalSheaf.SectionsSystem
import Canon.Lemmas.MicrolocalSheaf.Bootstrap
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Stalks of an inverse image and germs of sections

For `g : X ⟶ Y`, a map `u : A ⟶ g_* B` of flasque complexes has adjunct `g^* A ⟶ B`. The adjunct
is a quasi-isomorphism exactly when `u` is bijective on germs of sections at every point of `X`.

## Main results

* `TopCat.Sheaf.Microlocal.isIso_pullbackStalkHom`.
* `TopCat.Sheaf.Microlocal.quasiIso_adjunct_iff_germBijective`.
-/

universe v u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R] {S₁ S₂ : ShortComplex (ModuleCat.{v} R)}

/-- Every cycle of a short complex of modules is the image of an element of the cycles. -/
theorem exists_iCycles_eq_of_g_eq_zero (S : ShortComplex (ModuleCat.{v} R)) {z : S.X₂} (h : S.g z = 0) :
    ∃ c, S.iCycles c = z :=
  ⟨S.moduleCatCyclesIso.inv ⟨z, h⟩,
    ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles ⟨z, h⟩⟩

/-- A cycle has homology class zero exactly when it is a boundary. -/
theorem homologyπ_apply_eq_zero_iff (S : ShortComplex (ModuleCat.{v} R)) (c : S.cycles) :
    S.homologyπ c = 0 ↔ ∃ y, S.f y = S.iCycles c := by
  have hexact := (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk S.toCycles S.homologyπ (by simp)) S.homologyIsCokernel)
  rw [ShortComplex.moduleCat_exact_iff] at hexact
  have hi : Function.Injective S.iCycles := (ModuleCat.mono_iff_injective _).1 inferInstance
  have hf : ∀ y, S.iCycles (S.toCycles y) = S.f y :=
    fun y ↦ ConcreteCategory.congr_hom S.toCycles_i y
  refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hexact c h
    exact ⟨y, (hf y).symm.trans (congrArg S.iCycles hy)⟩
  · rw [← hi ((hf y).trans hy)]
    exact ConcreteCategory.congr_hom S.toCycles_comp_homologyπ y

/-- A map of short complexes of modules is a quasi-isomorphism exactly when, up to boundaries,
it is surjective on cycles and detects boundaries. -/
theorem quasiIso_iff_forall_cycle (φ : S₁ ⟶ S₂) :
    QuasiIso φ ↔ (∀ w, S₂.g w = 0 → ∃ z y, S₁.g z = 0 ∧ S₂.f y = φ.τ₂ z - w) ∧
      (∀ z y, S₁.g z = 0 → S₂.f y = φ.τ₂ z → ∃ x, S₁.f x = z) := by
  have hi : ∀ c, φ.τ₂ (S₁.iCycles c) = S₂.iCycles (cyclesMap φ c) :=
    fun c ↦ (ConcreteCategory.congr_hom (cyclesMap_i φ) c).symm
  have hπ : ∀ c, homologyMap φ (S₁.homologyπ c) = S₂.homologyπ (cyclesMap φ c) :=
    fun c ↦ ConcreteCategory.congr_hom (homologyπ_naturality φ) c
  have hg : ∀ (S : ShortComplex (ModuleCat.{v} R)) c, S.g (S.iCycles c) = 0 :=
    fun S c ↦ ConcreteCategory.congr_hom S.iCycles_g c
  have hs : ∀ (S : ShortComplex (ModuleCat.{v} R)), Function.Surjective S.homologyπ :=
    fun S ↦ (ModuleCat.epi_iff_surjective _).1 inferInstance
  rw [quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  constructor
  · refine fun ⟨hinj, hsurj⟩ ↦ ⟨fun w hw ↦ ?_, fun z y hz hy ↦ ?_⟩
    · obtain ⟨c', rfl⟩ := S₂.exists_iCycles_eq_of_g_eq_zero hw
      obtain ⟨a, ha⟩ := hsurj (S₂.homologyπ c')
      obtain ⟨c, rfl⟩ := hs S₁ a
      rw [hπ, ← sub_eq_zero, ← map_sub, homologyπ_apply_eq_zero_iff] at ha
      obtain ⟨y, hy⟩ := ha
      exact ⟨S₁.iCycles c, y, hg _ _, by rw [hy, map_sub, hi]⟩
    · obtain ⟨c, rfl⟩ := S₁.exists_iCycles_eq_of_g_eq_zero hz
      refine (S₁.homologyπ_apply_eq_zero_iff c).1 (hinj ?_)
      rw [map_zero, hπ, homologyπ_apply_eq_zero_iff]
      exact ⟨y, hy.trans (hi c)⟩
  · refine fun ⟨hsurj, hinj⟩ ↦ ⟨?_, fun b ↦ ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨c, rfl⟩ := hs S₁ a
      rw [hπ, homologyπ_apply_eq_zero_iff] at ha
      obtain ⟨y, hy⟩ := ha
      exact (S₁.homologyπ_apply_eq_zero_iff c).2 (hinj _ y (hg _ _) (hy.trans (hi c).symm))
    · obtain ⟨c', rfl⟩ := hs S₂ b
      obtain ⟨z, y, hz, hy⟩ := hsurj _ (hg S₂ c')
      obtain ⟨c, rfl⟩ := S₁.exists_iCycles_eq_of_g_eq_zero hz
      refine ⟨S₁.homologyπ c, ?_⟩
      rw [hπ, ← sub_eq_zero, ← map_sub, homologyπ_apply_eq_zero_iff]
      exact ⟨y, by rw [hy, hi, map_sub]⟩

end CategoryTheory.ShortComplex

namespace TopCat.Sheaf.Microlocal

open CohomologicalSystem SheafComplex

variable {R : Type u} [Ring R] {X Y : TopCat.{u}} (g : X ⟶ Y)

section Transpose

variable {P P' : Presheaf (ModuleCat.{u} R) Y} {Q Q' : Presheaf (ModuleCat.{u} R) X}

/-- The map of stalks given by a map of presheaves into a direct image. -/
def stalkTranspose (α : P ⟶ (Presheaf.pushforward (ModuleCat.{u} R) g).obj Q) (x : X) :
    P.stalk (g x) ⟶ Q.stalk x :=
  (Presheaf.stalkFunctor (ModuleCat.{u} R) (g x)).map α ≫
    Presheaf.stalkPushforward (ModuleCat.{u} R) g Q x

variable {g}

@[reassoc]
theorem germ_stalkTranspose (α : P ⟶ (Presheaf.pushforward (ModuleCat.{u} R) g).obj Q) (x : X)
    (U : Opens Y) (hU : g x ∈ U) :
    P.germ U (g x) hU ≫ stalkTranspose g α x =
      α.app (op U) ≫ Q.germ ((Opens.map g).obj U) x hU :=
  (Presheaf.stalkFunctor_map_germ_assoc U (g x) hU α _).trans
    (congrArg (α.app (op U) ≫ ·) (Presheaf.stalkPushforward_germ (ModuleCat.{u} R) g Q U x hU))

theorem stalkTranspose_comp (α : P ⟶ (Presheaf.pushforward (ModuleCat.{u} R) g).obj Q) (β : Q ⟶ Q')
    (x : X) : stalkTranspose g (α ≫ (Presheaf.pushforward (ModuleCat.{u} R) g).map β) x =
      stalkTranspose g α x ≫ (Presheaf.stalkFunctor (ModuleCat.{u} R) x).map β := by
  refine Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
  refine (germ_stalkTranspose _ x U hU).trans (Eq.trans ?_ (germ_stalkTranspose_assoc α x U hU _).symm)
  exact (Category.assoc _ _ _).trans (congrArg (α.app (op U) ≫ ·)
    (Presheaf.stalkFunctor_map_germ ((Opens.map g).obj U) x hU β).symm)

theorem comp_stalkTranspose (β : P' ⟶ P) (α : P ⟶ (Presheaf.pushforward (ModuleCat.{u} R) g).obj Q)
    (x : X) : stalkTranspose g (β ≫ α) x =
      (Presheaf.stalkFunctor (ModuleCat.{u} R) (g x)).map β ≫ stalkTranspose g α x := by
  simp only [stalkTranspose, Functor.map_comp]
  exact Category.assoc _ _ _

end Transpose

/-- The stalk at `g x` maps to the stalk at `x` of the pullback: germs are pulled back. -/
def pullbackStalkHom (F : TopCat.Sheaf (ModuleCat.{u} R) Y) (x : X) :
    (moduleStalk R (g x)).obj F ⟶
      (moduleStalk R x).obj ((pullback (ModuleCat.{u} R) g).obj F) :=
  stalkTranspose g ((pullbackPushforwardAdjunction (ModuleCat.{u} R) g).unit.app F).hom x

/-- Pulling germs back is natural in the sheaf. -/
theorem pullbackStalkHom_naturality {F F' : TopCat.Sheaf (ModuleCat.{u} R) Y} (f : F ⟶ F') (x : X) :
    pullbackStalkHom g F x ≫ (moduleStalk R x).map ((pullback (ModuleCat.{u} R) g).map f) =
      (moduleStalk R (g x)).map f ≫ pullbackStalkHom g F' x := by
  have h := congrArg (·.hom)
    ((pullbackPushforwardAdjunction (ModuleCat.{u} R) g).unit.naturality f)
  exact (stalkTranspose_comp (g := g)
    ((pullbackPushforwardAdjunction (ModuleCat.{u} R) g).unit.app F).hom
    ((pullback (ModuleCat.{u} R) g).map f).hom x).symm.trans
      ((congrArg (fun α ↦ stalkTranspose g α x) h.symm).trans (comp_stalkTranspose (g := g) f.hom
        ((pullbackPushforwardAdjunction (ModuleCat.{u} R) g).unit.app F').hom x))

/-- The stalk of a pullback at `x` is the stalk at `g x`, by pulling germs back. -/
theorem isIso_pullbackStalkHom (F : TopCat.Sheaf (ModuleCat.{u} R) Y) (x : X) :
    IsIso (pullbackStalkHom g F x) := by
  let adj := pullbackPushforwardAdjunction (ModuleCat.{u} R) g
  let padj := Presheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) g
  let P := (Presheaf.pullback (ModuleCat.{u} R) g).obj F.obj
  let η : P ⟶ ((pullback (ModuleCat.{u} R) g).obj F).obj :=
    (padj.homEquiv F.obj _).symm (adj.unit.app F).hom
  have hη : padj.unit.app F.obj ≫ (Presheaf.pushforward (ModuleCat.{u} R) g).map η =
      (adj.unit.app F).hom :=
    (padj.homEquiv_unit _ _ _).symm.trans ((padj.homEquiv F.obj _).apply_symm_apply _)
  let sadj := sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{u} R)
  let G₀ : TopCat.Sheaf (ModuleCat.{u} R) X := (presheafToSheaf _ _).obj P
  let s : G₀ ⟶ (pullback (ModuleCat.{u} R) g).obj F :=
    (sadj.homEquiv P _).symm η
  have hs : toSheafify _ P ≫ s.hom = η :=
    (sadj.homEquiv_unit _ _ _).symm.trans ((sadj.homEquiv P _).apply_symm_apply η)
  have hbij : ∀ G : TopCat.Sheaf (ModuleCat.{u} R) X,
      Function.Bijective fun φ : (pullback (ModuleCat.{u} R) g).obj F ⟶ G ↦ s ≫ φ := by
    intro G
    let e : ((pullback (ModuleCat.{u} R) g).obj F ⟶ G) ≃ ((presheafToSheaf _ _).obj P ⟶ G) :=
      ((adj.homEquiv F G).trans
        (fullyFaithfulSheafToPresheaf _ _).homEquiv).trans
        ((padj.homEquiv F.obj G.obj).symm.trans (sadj.homEquiv P G).symm)
    refine Eq.mp (congrArg Function.Bijective (funext fun φ ↦ ?_)) e.bijective
    apply (sadj.homEquiv P G).injective
    refine ((sadj.homEquiv P G).apply_symm_apply _).trans ?_
    apply (padj.homEquiv F.obj G.obj).injective
    refine ((padj.homEquiv F.obj G.obj).apply_symm_apply _).trans ?_
    have a : sadj.homEquiv P G (s ≫ φ) = η ≫ φ.hom :=
      (sadj.homEquiv_naturality_right s φ).trans
        (congrArg (· ≫ φ.hom) ((sadj.homEquiv P _).apply_symm_apply η))
    have b : padj.homEquiv F.obj G.obj (η ≫ φ.hom) =
        (adj.unit.app F).hom ≫ (Presheaf.pushforward (ModuleCat.{u} R) g).map φ.hom :=
      (padj.homEquiv_naturality_right η φ.hom).trans
        (congrArg (· ≫ _) ((padj.homEquiv _ _).apply_symm_apply _))
    exact (congrArg (·.hom) (adj.homEquiv_unit F G φ)).trans
      (b.symm.trans (congrArg (padj.homEquiv F.obj G.obj) a.symm))
  have hsIso : IsIso s := by
    obtain ⟨t, ht : s ≫ t = 𝟙 _⟩ := (hbij _).2 (𝟙 _)
    exact ⟨t, ht, (hbij _).1 (show s ≫ (t ≫ s) = s ≫ 𝟙 _ from (Category.assoc s t s).symm.trans
      ((congrArg (· ≫ s) ht).trans ((Category.id_comp s).trans (Category.comp_id s).symm)))⟩
  have h₁ : IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} R) x).map η) := by
    rw [← hs, Functor.map_comp]
    have := Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{u} R) P
    exact IsIso.comp_isIso' this (haveI := hsIso; Functor.map_isIso (moduleStalk R x) s)
  have e : pullbackStalkHom g F x = Presheaf.stalkPullbackHom (ModuleCat.{u} R) g F.obj x ≫
      (Presheaf.stalkFunctor (ModuleCat.{u} R) x).map η :=
    (congrArg (fun α ↦ stalkTranspose g α x) hη.symm).trans
      (stalkTranspose_comp (g := g) (padj.unit.app F.obj) η x)
  rw [e]
  exact IsIso.comp_isIso' (Presheaf.stalkPullbackIso (ModuleCat.{u} R) g F.obj x).isIso_hom h₁

variable {A : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) Y) ℤ}
  {B : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ}
  (u : A ⟶ ((pushforward (ModuleCat.{u} R) g).mapHomologicalComplex _).obj B)

/-- The map from the stalks at `g x` to the stalks at `x` given by `u`. -/
def stalkComparison (x : X) :
    ((moduleStalk R (g x)).mapHomologicalComplex (ComplexShape.up ℤ)).obj A ⟶
      ((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj B where
  f i := stalkTranspose g (u.f i).hom x
  comm' i j _ := by
    have h : u.f i ≫ (pushforward (ModuleCat.{u} R) g).map (B.d i j) = A.d i j ≫ u.f j := u.comm i j
    have h' : (u.f i).hom ≫ (Presheaf.pushforward (ModuleCat.{u} R) g).map (B.d i j).hom =
        (A.d i j).hom ≫ (u.f j).hom := congrArg (·.hom) h
    exact (stalkTranspose_comp (g := g) (u.f i).hom (B.d i j).hom x).symm.trans
      ((congrArg (fun α ↦ stalkTranspose g α x) h').trans
        (comp_stalkTranspose (g := g) (A.d i j).hom (u.f j).hom x))

variable {g u}

theorem stalkComparison_germ {x : X} {i : ℤ} {V : Opens Y} (hV : g x ∈ V) (a : sec A i V) :
    (stalkComparison g u x).f i ((A.X i).presheaf.germ V (g x) hV a) =
      (B.X i).presheaf.germ (Opens.comap g.hom V) x hV (sectionsMap u i V a) := by
  exact ConcreteCategory.congr_hom (germ_stalkTranspose (u.f i).hom x V hV) a

/-- The germ of a differential. -/
theorem stalk_d_germ {Z : TopCat.{u}} {C : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) Z) ℤ}
    {z : Z} {i j : ℤ} {W : Opens Z} (hW : z ∈ W) (a : sec C i W) :
    (((moduleStalk R z).mapHomologicalComplex (ComplexShape.up ℤ)).obj C).d i j
        ((C.X i).presheaf.germ W z hW a) = (C.X j).presheaf.germ W z hW (diff C i j W a) :=
  Presheaf.stalkFunctor_map_germ_apply W z hW (C.d i j).hom a

/-- The germ of a cocycle is a cocycle. -/
theorem stalk_d_cocycle {Z : TopCat.{u}} {C : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) Z) ℤ}
    {z : Z} {i : ℤ} {W : Opens Z} (hW : z ∈ W) (c : cocycles C i W) :
    (((moduleStalk R z).mapHomologicalComplex (ComplexShape.up ℤ)).obj C).d i (i + 1)
        ((C.X i).presheaf.germ W z hW c.1) = 0 :=
  (stalk_d_germ hW c.1).trans ((congrArg _ (c.2 (i + 1))).trans (map_zero _))

/-- The germ of a restriction. -/
theorem germ_res_sec {Z : TopCat.{u}} {C : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) Z) ℤ}
    {z : Z} {i : ℤ} {V W : Opens Z} (h : V ≤ W) (hV : z ∈ V) (a : sec C i W) :
    (C.X i).presheaf.germ V z hV (SheafComplex.res C h a) = (C.X i).presheaf.germ W z (h hV) a :=
  Presheaf.germ_res_apply _ (homOfLE h) z hV a

/-- A stalk element is the germ of a section. -/
theorem exists_sec_germ_eq {Z : TopCat.{u}} {C : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) Z) ℤ}
    {z : Z} {i : ℤ} (s : (moduleStalk R z).obj (C.X i)) :
    ∃ (W : Opens Z) (hW : z ∈ W) (a : sec C i W), (C.X i).presheaf.germ W z hW a = s :=
  Presheaf.exists_germ_eq (C.X i).presheaf s

/-- Sections with the same germ agree on a neighbourhood. -/
theorem exists_res_eq {Z : TopCat.{u}} {C : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) Z) ℤ}
    {z : Z} {i : ℤ} {V W : Opens Z} {hV : z ∈ V} {hW : z ∈ W} {a : sec C i V} {b : sec C i W}
    (h : (C.X i).presheaf.germ V z hV a = (C.X i).presheaf.germ W z hW b) :
    ∃ (U : Opens Z), z ∈ U ∧ ∃ (h₁ : U ≤ V) (h₂ : U ≤ W),
      SheafComplex.res C h₁ a = SheafComplex.res C h₂ b := by
  obtain ⟨U, hU, i₁, i₂, heq⟩ := Presheaf.germ_eq (C.X i).presheaf z hV hW a b h
  exact ⟨U, hU, i₁.le, i₂.le, heq⟩

/-- The stalk map of `u` is a quasi-isomorphism in degree `i` exactly when `u` is bijective on
germs of cocycles up to coboundaries at `x`. -/
theorem quasiIsoAt_stalkComparison_iff (hflA : ∀ i, (A.X i).IsFlasque) {n₀ : ℤ}
    (hbA : ∀ i < n₀, IsZero (A.X i)) (hflB : ∀ i, (B.X i).IsFlasque) {m₀ : ℤ}
    (hbB : ∀ i < m₀, IsZero (B.X i)) (x : X) (i : ℤ) :
    QuasiIsoAt (stalkComparison g u x) i ↔
      (sectionsComparison u hflA hbA hflB hbB).GermInjective {x} i {g x} ∧
        (sectionsComparison u hflA hbA hflB hbB).GermSurjective {x} i {g x} := by
  rw [quasiIsoAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
    ShortComplex.quasiIso_iff_forall_cycle]
  constructor
  · rintro ⟨hsurj, hinj⟩
    refine ⟨fun V hV a W hW hLW ha ↦ ?_, fun W hLW b ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := cohomologyClass_surjective A a
      have hxW : x ∈ W := hLW ⟨rfl, rfl⟩
      obtain ⟨e, -, he⟩ := (cohomologyClass_eq_zero_iff B _).1 ha
      obtain ⟨e', he'⟩ := hinj ((A.X i).presheaf.germ V (g x) (hV rfl) c.1)
        ((B.X (i - 1)).presheaf.germ W x hxW e)
        (stalk_d_cocycle (hV rfl) c)
        ((stalk_d_germ hxW e).trans (by
          rw [he]
          exact (germ_res_sec hW hxW _).trans (stalkComparison_germ (hV rfl) c.1).symm))
      obtain ⟨V₁, hxV₁, e₁, rfl⟩ := exists_sec_germ_eq e'
      obtain ⟨V₂, hxV₂, i₁, i₂, heq⟩ := exists_res_eq
        ((stalk_d_germ hxV₁ e₁).symm.trans he')
      refine ⟨V₂, i₂, Set.singleton_subset_iff.2 hxV₂, ?_⟩
      refine (cohomologyClass_eq_zero_iff A _).2 ⟨SheafComplex.res A i₁ e₁, isRel_bot _, ?_⟩
      rw [← res_diff]
      exact heq
    · obtain ⟨c, rfl⟩ := cohomologyClass_surjective B b
      have hxW : x ∈ W := hLW ⟨rfl, rfl⟩
      obtain ⟨z, y, hz, hy⟩ := hsurj ((B.X i).presheaf.germ W x hxW c.1)
        (stalk_d_cocycle hxW c)
      obtain ⟨V₁, hxV₁, a₁, rfl⟩ := exists_sec_germ_eq z
      obtain ⟨W₁, hxW₁, e₁, rfl⟩ := exists_sec_germ_eq y
      obtain ⟨V₂, hxV₂, i₁, i₂, heq⟩ := exists_res_eq (a := diff A i (i + 1) V₁ a₁) (b := 0)
        (hW := hxV₁) (((stalk_d_germ hxV₁ a₁).symm.trans hz).trans (map_zero _).symm)
      let a₂ : cocycles A i V₂ := ⟨SheafComplex.res A i₁ a₁, fun j ↦ by
        by_cases hj : i + 1 = j
        · subst hj
          rw [← res_diff]
          exact heq.trans (map_zero _)
        · exact diff_of_ne hj _⟩
      let W₂ : Opens X := W ⊓ W₁ ⊓ Opens.comap g.hom V₂
      have hxW₂ : x ∈ W₂ := ⟨⟨hxW, hxW₁⟩, hxV₂⟩
      have key : (B.X i).presheaf.germ W₂ x hxW₂ (SheafComplex.res B inf_le_right
          (sectionsMap u i V₂ a₂.1) - SheafComplex.res B (inf_le_left.trans inf_le_left) c.1) =
          (B.X i).presheaf.germ W₂ x hxW₂ (diff B (i - 1) i W₂
            (SheafComplex.res B (inf_le_left.trans inf_le_right) e₁)) := by
        rw [map_sub, germ_res_sec, germ_res_sec, ← res_diff, germ_res_sec]
        refine Eq.trans ?_ ((stalk_d_germ hxW₁ e₁).symm.trans hy).symm
        congr 1
        refine ((stalkComparison_germ hxV₁ a₁).trans ?_).symm
        rw [show sectionsMap u i V₂ a₂.1 = SheafComplex.res B (OrderHomClass.mono _ i₁)
          (sectionsMap u i V₁ a₁) from sectionsMap_res u i₁ a₁, germ_res_sec]
      obtain ⟨W₃, hxW₃, j₁, j₂, hW₃⟩ := exists_res_eq key
      refine ⟨V₂, Set.singleton_subset_iff.2 hxV₂, cohomologyClass A a₂, W₃,
        j₁.trans (inf_le_left.trans inf_le_left), j₁.trans inf_le_right,
        fun y hy ↦ (Set.mem_singleton_iff.1 hy.1) ▸ hxW₃, ?_⟩
      refine (cohomologyClass_eq_iff B _ _).2
        ⟨SheafComplex.res B (j₂.trans (inf_le_left.trans inf_le_right)) e₁, isRel_bot _, ?_⟩
      have h := hW₃
      change SheafComplex.res B j₁ _ = SheafComplex.res B j₂ _ at h
      rw [map_sub, SheafComplex.res_res, SheafComplex.res_res, res_diff, SheafComplex.res_res] at h
      exact h.symm
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun w hw ↦ ?_, fun z y hz hy ↦ ?_⟩
    · obtain ⟨W₁, hxW₁, b₁, rfl⟩ := exists_sec_germ_eq w
      obtain ⟨W, hxW, i₁, i₂, heq⟩ := exists_res_eq (a := diff B i (i + 1) W₁ b₁) (b := 0)
        (hW := hxW₁) (((stalk_d_germ hxW₁ b₁).symm.trans hw).trans (map_zero _).symm)
      let c : cocycles B i W := ⟨SheafComplex.res B i₁ b₁, fun j ↦ by
        by_cases hj : i + 1 = j
        · subst hj
          rw [← res_diff]
          exact heq.trans (map_zero _)
        · exact diff_of_ne hj _⟩
      obtain ⟨V, hxV, a, W', h₁, h₂, h₃, ha⟩ := hsurj W
        (fun y hy ↦ (Set.mem_singleton_iff.1 hy.1) ▸ hxW) (cohomologyClass B c)
      obtain ⟨a, rfl⟩ := cohomologyClass_surjective A a
      obtain ⟨e, -, he⟩ := (cohomologyClass_eq_iff B _ _).1 ha
      have hxW' : x ∈ W' := h₃ ⟨rfl, rfl⟩
      refine ⟨(A.X i).presheaf.germ V (g x) (hxV rfl) a.1, (B.X (i - 1)).presheaf.germ W' x hxW' e,
        stalk_d_cocycle (hxV rfl) a, ?_⟩
      refine (stalk_d_germ hxW' e).trans ?_
      rw [he]
      refine (map_sub _ _ _).trans (congrArg₂ (· - ·) ?_ ?_)
      · exact (germ_res_sec h₂ hxW' _).trans (stalkComparison_germ (hxV rfl) a.1).symm
      · exact (germ_res_sec h₁ hxW' _).trans (germ_res_sec i₁ hxW _)
    · obtain ⟨V₁, hxV₁, a₁, rfl⟩ := exists_sec_germ_eq z
      obtain ⟨W₁, hxW₁, e₁, rfl⟩ := exists_sec_germ_eq y
      obtain ⟨V, hxV, i₁, i₂, heq⟩ := exists_res_eq (a := diff A i (i + 1) V₁ a₁) (b := 0)
        (hW := hxV₁) (((stalk_d_germ hxV₁ a₁).symm.trans hz).trans (map_zero _).symm)
      let a : cocycles A i V := ⟨SheafComplex.res A i₁ a₁, fun j ↦ by
        by_cases hj : i + 1 = j
        · subst hj
          rw [← res_diff]
          exact heq.trans (map_zero _)
        · exact diff_of_ne hj _⟩
      let W₂ : Opens X := W₁ ⊓ Opens.comap g.hom V
      have key : (B.X i).presheaf.germ W₂ x ⟨hxW₁, hxV⟩
          (diff B (i - 1) i W₂ (SheafComplex.res B inf_le_left e₁)) =
          (B.X i).presheaf.germ W₂ x ⟨hxW₁, hxV⟩
            (SheafComplex.res B inf_le_right (sectionsMap u i V a.1)) := by
        rw [← res_diff]
        refine (germ_res_sec inf_le_left _ _).trans (Eq.trans ?_ (germ_res_sec inf_le_right _ _).symm)
        refine ((stalk_d_germ hxW₁ e₁).symm.trans hy).trans ((stalkComparison_germ hxV₁ a₁).trans ?_)
        rw [show sectionsMap u i V a.1 = SheafComplex.res B (OrderHomClass.mono _ i₁)
          (sectionsMap u i V₁ a₁) from sectionsMap_res u i₁ a₁]
        exact (germ_res_sec (C := B) (OrderHomClass.mono _ i₁) hxV _).symm
      obtain ⟨W₃, hxW₃, j₁, j₂, hW₃⟩ := exists_res_eq key
      obtain ⟨V', hV', hxV', ha⟩ := hinj V (Set.singleton_subset_iff.2 hxV) (cohomologyClass A a) W₃
        (j₂.trans inf_le_right) (fun y hy ↦ (Set.mem_singleton_iff.1 hy.1) ▸ hxW₃)
        ((cohomologyClass_eq_zero_iff B _).2
          ⟨SheafComplex.res B (j₁.trans inf_le_left) e₁, isRel_bot _, by
            have h := hW₃
            change SheafComplex.res B j₁ _ = SheafComplex.res B j₂ _ at h
            rw [res_diff, SheafComplex.res_res, SheafComplex.res_res] at h
            exact h⟩)
      obtain ⟨e, -, he⟩ := (cohomologyClass_eq_zero_iff A _).1 ha
      refine ⟨(A.X (i - 1)).presheaf.germ V' (g x) (hxV' rfl) e, (stalk_d_germ (hxV' rfl) e).trans ?_⟩
      rw [he]
      exact (germ_res_sec hV' _ _).trans (germ_res_sec i₁ hxV _)

/-- A map of complexes of sheaves is a quasi-isomorphism in a degree exactly when it is one on
every stalk. -/
theorem quasiIsoAt_iff_stalk {Z : TopCat.{u}}
    {C D : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) Z) ℤ} (φ : C ⟶ D) (i : ℤ) :
    QuasiIsoAt φ i ↔
      ∀ z, QuasiIsoAt (((moduleStalk R z).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) i := by
  refine ⟨fun h z ↦ inferInstance, fun h ↦ ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, Presheaf.isIso_iff_stalkFunctor_map_iso]
  intro z
  have hz := (quasiIsoAt_iff_isIso_homologyMap _ _).1 (h z)
  change IsIso ((moduleStalk R z).map (HomologicalComplex.homologyMap φ i))
  have e := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ i).map φ) (moduleStalk R z)
  exact (Iso.inv_comp_eq _).2 e ▸
    IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso' hz (Iso.isIso_hom _))

/-- On stalks a map into a push-forward is a quasi-isomorphism exactly when its adjunct is. -/
theorem quasiIsoAt_stalkComparison_adjunct_iff (x : X) (i : ℤ) :
    QuasiIsoAt (stalkComparison g u x) i ↔
      QuasiIsoAt (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((pullbackPushforwardAdjunction (ModuleCat.{u} R) g).mapComplexes.homEquiv A B).symm u))
          i := by
  let φ := ((pullbackPushforwardAdjunction (ModuleCat.{u} R) g).mapComplexes.homEquiv A B).symm u
  have hfac : ∀ (j : ℤ), (stalkComparison g u x).f j =
      pullbackStalkHom g (A.X j) x ≫
        (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).map φ).f j := by
    intro j
    refine Eq.trans ?_ (stalkTranspose_comp _ _ x)
    refine congrArg (fun α ↦ stalkTranspose g α x) ?_
    exact congrArg (fun ψ ↦ (ψ.f j).hom)
      ((((pullbackPushforwardAdjunction (ModuleCat.{u} R) g).mapComplexes.homEquiv A B).apply_symm_apply
        u).symm.trans (Adjunction.homEquiv_unit _ _ _ _))
  let P : ((moduleStalk R (g x)).mapHomologicalComplex (ComplexShape.up ℤ)).obj A ⟶
      ((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((pullback (ModuleCat.{u} R) g).mapHomologicalComplex _).obj A) :=
    { f := fun j ↦ pullbackStalkHom g (A.X j) x
      comm' := fun j k _ ↦ pullbackStalkHom_naturality g (A.d j k) x }
  have : ∀ j, IsIso (P.f j) := fun j ↦ isIso_pullbackStalkHom g (A.X j) x
  have : IsIso P := HomologicalComplex.Hom.isIso_of_components _
  rw [show stalkComparison g u x = P ≫
    ((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).map φ from
      HomologicalComplex.hom_ext _ _ hfac]
  exact quasiIsoAt_iff_comp_left _ _ i

/-- **Adjunct and germs.** The adjunct `g^* A ⟶ B` of `u : A ⟶ g_* B` is a quasi-isomorphism
exactly when `u` is bijective on germs at every point. -/
theorem quasiIso_adjunct_iff_germBijective (hflA : ∀ i, (A.X i).IsFlasque) {n₀ : ℤ}
    (hbA : ∀ i < n₀, IsZero (A.X i)) (hflB : ∀ i, (B.X i).IsFlasque) {m₀ : ℤ}
    (hbB : ∀ i < m₀, IsZero (B.X i)) :
    QuasiIso (((pullbackPushforwardAdjunction (ModuleCat.{u} R) g).mapComplexes.homEquiv A B).symm u)
      ↔ ∀ (i : ℤ) (x : X),
      (sectionsComparison u hflA hbA hflB hbB).GermInjective {x} i {g x} ∧
        (sectionsComparison u hflA hbA hflB hbB).GermSurjective {x} i {g x} := by
  simp only [← quasiIsoAt_stalkComparison_iff, quasiIsoAt_stalkComparison_adjunct_iff, quasiIso_iff]
  exact forall_congr' fun i ↦ quasiIsoAt_iff_stalk _ i

end TopCat.Sheaf.Microlocal
