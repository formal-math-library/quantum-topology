import Canon.ClassicalLanglands.StackLineBundle.TensorPower
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackClass
import Canon.Lemmas.StatementNotions.AmpleGenerator.Restriction
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Line bundles given by units

A line bundle on a stack with a generator at every object is given by the units by which the
generators change along the arrows.

## Main definitions

* `StatementNotions.HasCocycle L c`: the module `L` has generators with units `c`.
* `StatementNotions.ofCocycle`: the line bundle with given units.

## Main results

* `StatementNotions.HasCocycle.nonempty_iso`: the units determine the line bundle.
* `StatementNotions.HasCocycle.isLineBundle`: a module with generators is a line bundle.
* `StatementNotions.HasCocycle.tensorPow`: tensor powers.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory Limits AlgebraicGeometry StackModule

namespace StatementNotions

open Scheme.Modules hiding pullback

section Generators

variable {S T : Scheme.{u}} {M N : T.Modules} {e : Γ(M, ⊤)}

/-- Maps of modules that agree on a generator agree. -/
theorem hom_ext_of_isGenerator (he : IsGenerator M e) {φ ψ : M ⟶ N} (h : φ.app ⊤ e = ψ.app ⊤ e) :
    φ = ψ :=
  hom_ext_of_generators (V := fun _ : Unit => ⊤) (by simp) (fun _ => he) fun _ => h

/-- Two generators are matched by an isomorphism. -/
theorem exists_iso_app_eq {e' : Γ(N, ⊤)} (he : IsGenerator M e) (he' : IsGenerator N e') :
    ∃ φ : M ≅ N, φ.hom.app ⊤ e = e' := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_iso_of_generators (V := fun _ : Unit => ⊤)
    (e := fun _ => e) (e' := fun _ => e') (by simp) (fun _ => he) (fun _ => he')
    fun _ _ x hx => ⟨_, le_rfl, 1, hx, (one_smul _ _).symm, (one_smul _ _).symm⟩
  exact ⟨φ, hφ ()⟩

end Generators

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L L' : StackModule π}
  {c c' : ∀ {a b : Y}, (a ⟶ b) → Γ((π.obj a).left, ⊤)}

variable (L c) in
/-- The module `L` has generators at all objects, and along an arrow `f` they change by `c f`. -/
def HasCocycle : Prop :=
  ∃ e : ∀ y, Γ(L.obj y, ⊤), (∀ y, IsGenerator (L.obj y) (e y)) ∧ ∀ {a b : Y} (f : a ⟶ b),
    restrictSection L f (e b) = c f • e a

theorem HasCocycle.congr (h : HasCocycle L c) (hc : ∀ {a b : Y} (f : a ⟶ b), c f = c' f) :
    HasCocycle L c' := by
  obtain ⟨e, he, he'⟩ := h
  exact ⟨e, he, fun f => (he' f).trans (congrArg (· • _) (hc f))⟩

/-- **The units determine the line bundle.** -/
theorem HasCocycle.nonempty_iso (h : HasCocycle L c) (h' : HasCocycle L' c) :
    Nonempty (L ≅ L') := by
  obtain ⟨e, he, hc⟩ := h
  obtain ⟨e', he', hc'⟩ := h'
  choose φ hφ using fun y => exists_iso_app_eq (he y) (he' y)
  refine ⟨isoMk φ fun {a b} f => hom_ext_of_isGenerator ((he b).pullback_top _) ?_⟩
  refine (congrArg ((L'.map f).app ⊤) (pullbackSection_naturality _ _ _)).trans ?_
  rw [hφ]
  refine (hc' f).trans (Eq.trans ?_ (congrArg ((φ a).hom.app ⊤) (hc f)).symm)
  rw [Scheme.Modules.Hom.app_smul, hφ]

/-- The units of a tensor product. -/
theorem HasCocycle.tensor (h : HasCocycle L c) (h' : HasCocycle L' c') :
    HasCocycle (L.tensor L') fun f => c f * c' f := by
  obtain ⟨e, he, hc⟩ := h
  obtain ⟨e', he', hc'⟩ := h'
  refine ⟨fun y => tmul (e y) (e' y), fun y => (he y).tmul (he' y), fun {a b} f => ?_⟩
  refine (restrictSection_tmul f _ _).trans ?_
  rw [hc, hc', smul_tmul_left, tmul_smul_right, smul_smul]
  rfl

/-- The structure sheaf is given by ones. -/
theorem hasCocycle_const : HasCocycle (const π (structureModule B)) fun _ => 1 :=
  ⟨fun y => pullbackSectionHom (π.obj y).hom _ (V := ⊤) le_rfl (oneSection B),
    fun _ => (isGenerator_oneSection B).pullback_top _,
    fun f => (restrictSection_const f _ _).trans (one_smul _ _).symm⟩

/-- The units of a tensor power are the powers. -/
theorem HasCocycle.tensorPow (h : HasCocycle L c) :
    ∀ m, HasCocycle (L.tensorPow m) fun f => c f ^ m
  | 0 => by simp only [pow_zero]; exact hasCocycle_const
  | m + 1 => by simp only [pow_succ]; exact (h.tensorPow m).tensor h

/-- The units of an inverse image. -/
theorem HasCocycle.pullback (h : HasCocycle L c) {Z : Type w'} [Category.{v'} Z] (F : Z ⥤ Y) :
    HasCocycle (L.pullback F) fun f => c (F.map f) := by
  obtain ⟨e, he, hc⟩ := h
  exact ⟨fun z => e (F.obj z), fun z => he (F.obj z), fun f => hc (F.map f)⟩

/-- Functions that change by the inverses of the units give a section. -/
theorem HasCocycle.sections_ne_bot (h : HasCocycle L c) (s : ∀ y, Γ((π.obj y).left, ⊤))
    (hs : ∀ {a b : Y} (f : a ⟶ b), (π.map f).left.appTop (s b) * c f = s a) {y : Y}
    (hy : s y ≠ 0) : L.sections ≠ ⊥ := by
  obtain ⟨e, he, hc⟩ := h
  refine (Submodule.ne_bot_iff _).2 ⟨fun y => s y • e y, fun a b f => ?_, fun h0 => hy ?_⟩
  · refine (congrArg ((L.map f).app ⊤) (res_self _).symm).trans ?_
    refine (restrictSection_smul f _ _).trans ?_
    rw [hc, smul_smul, hs]
  · refine (he y ⊤ le_rfl).1 ?_
    dsimp only
    rw [res_self, zero_smul]
    exact congrFun h0 y

/-- **A module with generators is a line bundle.** -/
theorem HasCocycle.isLineBundle (h : HasCocycle L c) : L.IsLineBundle := by
  obtain ⟨e, he, -⟩ := h
  exact ⟨fun y => isLocallyFreeOfRank_one
    (isInvertible_of_isGenerator fun _ => ⟨⊤, trivial, _, he y⟩)⟩

section OfCocycle

/-- The structure sheaves of two schemes are matched up to a unit. -/
theorem exists_iso_app_oneSection {S T : Scheme.{u}} (g : S ⟶ T) (r : Γ(S, ⊤)ˣ) :
    ∃ φ : (Scheme.Modules.pullback g).obj (structureModule T) ≅ structureModule S,
      φ.hom.app ⊤ (pullbackSectionHom g _ (V := ⊤) le_rfl (oneSection T)) =
        (r : Γ(S, ⊤)) • oneSection S :=
  exists_iso_app_eq ((isGenerator_oneSection T).pullback_top g)
    ((isGenerator_oneSection S).smul r.isUnit)

variable (u : ∀ {a b : Y}, (a ⟶ b) → Γ((π.obj a).left, ⊤)ˣ)
  (hu : ∀ {a b d : Y} (f : a ⟶ b) (g : b ⟶ d),
    (u (f ≫ g)).val = (π.map f).left.appTop (u g).val * (u f).val)

/-- The line bundle given by units with the cocycle property. -/
def ofCocycle : StackModule π where
  obj y := structureModule (π.obj y).left
  map f := (exists_iso_app_oneSection (π.map f).left (u f)).choose.hom
  isIso_map _ := inferInstance
  map_comp {a b d} f g := by
    have h {a b : Y} (f : a ⟶ b) := (exists_iso_app_oneSection (π.map f).left (u f)).choose_spec
    have hfg : (π.map (f ≫ g)).left = (π.map f).left ≫ (π.map g).left := by simp
    refine FurtherNotions.PullbackCoherence.map_comp_of_eq hfg.symm
      (hom_ext_of_isGenerator ((isGenerator_oneSection _).pullback_top _) ((h (f ≫ g)).trans ?_))
    simp -implicitDefEqProofs only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have htop {S T : Scheme.{u}} (q : S ⟶ T) : ⊤ ≤ q ⁻¹ᵁ ⊤ := le_rfl
    rw [pullbackComp_inv_pullbackSection hfg _ (htop _) (htop _), pullbackSection_naturality,
      h g, pullbackSection_smul, Scheme.Modules.Hom.app_smul, h f, hu, mul_smul, smul_smul,
      smul_smul, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  isQuasicoherent _ := inferInstance

theorem hasCocycle_ofCocycle : HasCocycle (ofCocycle u hu) fun f => u f :=
  ⟨fun _ => oneSection _, fun _ => isGenerator_oneSection _,
    fun f => (exists_iso_app_oneSection (π.map f).left (u f)).choose_spec⟩

end OfCocycle

end StatementNotions

end
