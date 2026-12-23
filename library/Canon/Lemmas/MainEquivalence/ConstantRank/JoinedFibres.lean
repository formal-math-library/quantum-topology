import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorEquivalence
import Canon.Lemmas.MainEquivalence.ConstantRank.AlongCurve
import Canon.Lemmas.MainEquivalence.ConstantRank.UpToTorsion
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Bijectivity at the points of a curve

Let `R` be the ring of a smooth affine curve, let `Φ` embed the modules over `R` into a triangulated
category, let `L ⊣ G` be an adjunction such that the maps from `L X` to the image of a module are
its elements, and let `e` be an exact functor such that the maps from `e X` to the images of the
points have constant rank.  If `e` is bijective on the maps from `X` at one point, or at the general
point, then it is so at each point where it does not kill these maps.

## Main results

* `SatakeTheory.MainEquivalence.homBijectiveFrom_iff`
* `SatakeTheory.MainEquivalence.finrank_of_homBijectiveFrom`: the rank, from one point.
* `SatakeTheory.MainEquivalence.finrank_of_isBijectiveUpToTorsion`: the rank, from the general point.
* `SatakeTheory.MainEquivalence.homBijectiveFrom_of_finrank`: the rank decides.
-/

universe v u

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.MainEquivalence

section Shift

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]

/-- Bijectivity on the maps to shifts is bijectivity on the maps from shifts. -/
theorem homBijectiveFrom_iff (F : C ⥤ D) [F.CommShift ℤ] {X N : C} :
    F.homBijectiveFrom X N ↔ ∀ i : ℤ, Function.Bijective (F.map : (X⟦i⟧ ⟶ N) → _) :=
  ⟨fun h i => F.map_bijective_of_iso (Iso.refl _)
    ((shiftFunctorCompIsoId C (-i) i (neg_add_cancel i)).app N) (F.map_bijective_shift (h (-i)) i),
  fun h i => F.map_bijective_of_iso ((shiftFunctorCompIsoId C (-i) i (neg_add_cancel i)).app X)
    (Iso.refl _) (F.map_bijective_shift (h (-i)) i)⟩

variable [Preadditive C] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]

/-- There are no maps from a shift to the value of a right adjoint if there are none on the other
side. -/
theorem hom_shift_rightAdjoint_eq_zero {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G) [G.CommShift ℤ]
    {X : D} {M : C} {i j : ℤ} (hij : i + j = 0) (h : ∀ f : L.obj X ⟶ M⟦j⟧, f = 0)
    (g : X⟦i⟧ ⟶ G.obj M) : g = 0 := by
  refine (shiftFunctor D j).map_injective ?_
  rw [Functor.map_zero]
  refine (cancel_epi ((shiftFunctorCompIsoId D i j hij).inv.app X)).1
    ((cancel_mono ((G.commShiftIso j).inv.app M)).1 ((adj.homEquiv _ _).symm.injective ?_))
  exact (h _).trans (h _).symm

end Shift

/-- Modules over a domain have the same rank if there is a map between them whose kernel and
cokernel are torsion. -/
theorem finrank_eq_of_torsion {R : Type u} {M N : Type v} [CommRing R] [IsDomain R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N)
    (h : ∀ x, f x = 0 → ∃ r : R, r ≠ 0 ∧ r • x = 0) (h' : ∀ y, ∃ r : R, r ≠ 0 ∧ ∃ x, f x = r • y) :
    Module.finrank R M = Module.finrank R N := by
  refine congrArg Cardinal.toNat ?_
  have h₁ : Module.rank R (LinearMap.ker f) = 0 := rank_eq_zero_iff.2 fun x =>
    (h x x.2).imp fun r hr => ⟨hr.1, Subtype.ext hr.2⟩
  have h₂ : Module.rank R (N ⧸ LinearMap.range f) = 0 := rank_eq_zero_iff.2 fun y => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨r, hr, x, hx⟩ := h' y
    exact ⟨r, hr, (Submodule.Quotient.mk_eq_zero _).2 ⟨x, hx⟩⟩
  rw [← f.rank_range_add_rank_ker, h₁, add_zero,
    ← Submodule.rank_quotient_add_rank (LinearMap.range f), h₂, zero_add]

variable {C D E : Type*} [Category* C] [Category.{v} D] [Category.{v} E] [Preadditive C]
  [Preadditive D] [Preadditive E] [HasShift D ℤ] {R : Type u} [CommRing R]

section Elements

variable (Φ : ModuleCat.{u} R ⥤ C) [Φ.Additive] {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G) [G.Additive]
  {X : D} (l : ∀ V : ModuleCat.{u} R, (L.obj X ⟶ Φ.obj V) ≃+ V)
  (hl : ∀ (V W : ModuleCat.{u} R) (f : V ⟶ W) (a), l W (a ≫ Φ.map f) = f (l V a))

include adj hl

/-- The maps to the image of a module are its elements. -/
theorem nonempty_hom_image_equiv (V : ModuleCat.{u} R) :
    Nonempty ((homFunctor R (Φ ⋙ G) (X⟦(0 : ℤ)⟧)).obj V ≃ₗ[R] V) := by
  have := adj.left_adjoint_additive
  let i := (shiftFunctorZero D ℤ).app X
  let a : (X⟦(0 : ℤ)⟧ ⟶ G.obj (Φ.obj V)) ≃+ V :=
    { toFun := fun g => l V ((adj.homEquiv _ _).symm (i.inv ≫ g))
      invFun := fun v => i.hom ≫ adj.homEquiv _ _ ((l V).symm v)
      left_inv := fun g => by simp
      right_inv := fun v => by simp
      map_add' := fun f g => by
        rw [← map_add]
        refine congrArg (l V) ?_
        rw [adj.homEquiv_counit, adj.homEquiv_counit, adj.homEquiv_counit, Preadditive.comp_add,
          Functor.map_add, Preadditive.add_comp] }
  have ha (r : R) (g : X⟦(0 : ℤ)⟧ ⟶ G.obj (Φ.obj V)) :
      a (g ≫ G.map (Φ.map (r • 𝟙 V))) = r • a g := by
    change l V ((adj.homEquiv _ _).symm (i.inv ≫ g ≫ G.map (Φ.map (r • 𝟙 V)))) = _
    rw [← Category.assoc, adj.homEquiv_naturality_right_symm, hl]
    rfl
  exact ⟨{ a with map_smul' := ha }⟩

end Elements

variable [HasShift C ℤ] [HasShift E ℤ] [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated C] [Pretriangulated D]
  [Pretriangulated E] (Φ : ModuleCat.{u} R ⥤ C) [Φ.Additive] {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G)
  [G.CommShift ℤ] [G.IsTriangulated] (e : D ⥤ E) [e.CommShift ℤ] [e.IsTriangulated] {X : D}
  (l : ∀ V : ModuleCat.{u} R, (L.obj X ⟶ Φ.obj V) ≃+ V)
  (hl : ∀ (V W : ModuleCat.{u} R) (f : V ⟶ W) (a), l W (a ≫ Φ.map f) = f (l V a))
  (hl' : ∀ i : ℤ, i ≠ 0 → ∀ (V : ModuleCat.{u} R) (f : L.obj X ⟶ (Φ.obj V)⟦i⟧), f = 0)

include adj hl hl'

/-- The maps from the shifts of `X` to the image of a quotient of the ring. -/
theorem nonempty_hom_fun_equiv {V : ModuleCat.{u} R} {I : Ideal R} (a : V ≃ₗ[R] R ⧸ I) (i : ℤ) :
    Nonempty ((homFunctor R (Φ ⋙ G) (X⟦i⟧)).obj V ≃ₗ[R]
      (Fin (if i = 0 then 1 else 0) → R ⧸ I)) := by
  by_cases hi : i = 0
  · subst hi
    obtain ⟨b⟩ := nonempty_hom_image_equiv Φ adj l hl V
    exact ⟨b ≪≫ₗ a ≪≫ₗ (LinearEquiv.funUnique (Fin 1) R (R ⧸ I)).symm⟩
  · have h₁ (g : X⟦i⟧ ⟶ G.obj (Φ.obj V)) : g = 0 :=
      hom_shift_rightAdjoint_eq_zero adj (add_neg_cancel i) (hl' (-i) (neg_ne_zero.2 hi) V) g
    have : Subsingleton ((homFunctor R (Φ ⋙ G) (X⟦i⟧)).obj V) :=
      ⟨fun g g' => (h₁ g).trans (h₁ g').symm⟩
    rw [if_neg hi]
    exact ⟨0⟩

/-- **The rank from the general point**: the maps from `e X` to the image of the ring have the rank
of the ring if `e` is bijective on the maps from `X` up to torsion. -/
theorem finrank_of_isBijectiveUpToTorsion [IsDomain R] [Φ.Full]
    (h : IsBijectiveUpToTorsion e X G (Φ.obj (ModuleCat.of R R))) (i : ℤ) :
    Module.finrank R ((homFunctor R (Φ ⋙ G ⋙ e) ((e.obj X)⟦i⟧)).obj (ModuleCat.of R R)) =
      if i = 0 then 1 else 0 := by
  have key (f : Φ.obj (ModuleCat.of R R) ⟶ Φ.obj (ModuleCat.of R R)) (hf : f ≠ 0) :
      ∃ r : R, r ≠ 0 ∧ f = Φ.map (r • 𝟙 _) := by
    obtain ⟨f, rfl⟩ := Φ.map_surjective f
    have h₁ : f = f.hom 1 • 𝟙 _ := ModuleCat.hom_ext (LinearMap.ext_ring (mul_one _).symm)
    exact ⟨f.hom 1, fun h₂ => hf (by rw [h₁, h₂, zero_smul, Φ.map_zero]), congrArg _ h₁⟩
  obtain ⟨a⟩ := nonempty_homFunctor_equiv R (Φ ⋙ G ⋙ e) ((e.commShiftIso i).app X)
    (ModuleCat.of R R)
  let c : (R ⧸ (⊥ : Ideal R)) ≃ₗ[R] R := Submodule.quotEquivOfEqBot ⊥ rfl
  obtain ⟨b⟩ := nonempty_hom_fun_equiv Φ adj l hl hl' (V := ModuleCat.of R R) c.symm i
  let F := ((mapHom R (Φ ⋙ G) (X⟦i⟧) e).app (ModuleCat.of R R)).hom
  refine a.finrank_eq.symm.trans ((finrank_eq_of_torsion F (fun g hg => ?_) fun g => ?_).symm.trans
    ((b ≪≫ₗ LinearEquiv.piCongrRight fun _ => c).finrank_eq.trans (Module.finrank_fin_fun R)))
  · obtain ⟨f, hf, h₁⟩ := (h i).1 g hg
    obtain ⟨r, hr, rfl⟩ := key f hf
    exact ⟨r, hr, h₁⟩
  · obtain ⟨f, hf, g', h₁⟩ := (h i).2 g
    obtain ⟨r, hr, rfl⟩ := key f hf
    exact ⟨r, hr, g', h₁⟩

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Algebra K R]
  [Algebra.FiniteType K R] [IsDedekindDomain R] {t : R} {δ : Derivation K R R} (hδ : δ t = 1)
  (h₀ : ∀ (M : ModuleCat.{u} R) (f : (Φ.obj (ModuleCat.of R R))⟦(1 : ℤ)⟧ ⟶ Φ.obj M), f = 0)
  (hΦ : ∀ S : ShortComplex (ModuleCat.{u} R), S.ShortExact →
    ∃ d, Triangle.mk (Φ.map S.f) (Φ.map S.g) d ∈ distTriang C)
  (h : ∀ (δ : Derivation K R R) (I : Ideal R) (d), Triangle.mk (Φ.map (jetSequence δ I).f)
    (Φ.map (jetSequence δ I).g) d ∈ distTriang C → ∀ (i : ℤ)
      (g : (e.obj X)⟦i⟧ ⟶ (G ⋙ e).obj (Φ.obj (ModuleCat.of R (R ⧸ I)))), g ≫ (G ⋙ e).map d = 0)
  (hfin : ∀ i : ℤ, Module.Finite R
    ((homFunctor R (Φ ⋙ G ⋙ e) ((e.obj X)⟦i⟧)).obj (ModuleCat.of R R))) {m : Ideal R} [m.IsMaximal]

include hδ h₀ hΦ h hfin

/-- **The rank from one point**: the maps from `e X` to the image of the ring have the rank of the
ring if `e` is bijective on the maps from `X` at one point. -/
theorem finrank_of_homBijectiveFrom
    (hm : e.homBijectiveFrom X (G.obj (Φ.obj (ModuleCat.of R (R ⧸ m))))) (i : ℤ) :
    Module.finrank R ((homFunctor R (Φ ⋙ G ⋙ e) ((e.obj X)⟦i⟧)).obj (ModuleCat.of R R)) =
      if i = 0 then 1 else 0 := by
  let := Ideal.Quotient.field m
  obtain ⟨a⟩ := nonempty_homFunctor_equiv R (Φ ⋙ G ⋙ e) ((e.commShiftIso i).app X)
    (ModuleCat.of R (R ⧸ m))
  obtain ⟨b⟩ := nonempty_hom_fun_equiv Φ adj l hl hl' (V := ModuleCat.of R (R ⧸ m)) (.refl _ _) i
  obtain ⟨c⟩ := nonempty_equiv_fun_finrank hδ Φ h₀ hΦ (G ⋙ e) h hfin i m
  let f := LinearEquiv.ofBijective ((mapHom R (Φ ⋙ G) (X⟦i⟧) e).app (ModuleCat.of R (R ⧸ m))).hom
    ((homBijectiveFrom_iff e).1 hm i)
  have h₁ := ((b.symm ≪≫ₗ f ≪≫ₗ a ≪≫ₗ c).extendScalarsOfSurjective (S := R ⧸ m)
    Ideal.Quotient.mk_surjective).finrank_eq
  rwa [Module.finrank_fin_fun, Module.finrank_fin_fun, eq_comm] at h₁

/-- **The rank decides**: if the maps from `e X` to the image of the ring have the rank of the ring,
then `e` is bijective on the maps from `X` at each point where it does not kill them. -/
theorem homBijectiveFrom_of_finrank (hn : ∀ i : ℤ,
      Module.finrank R ((homFunctor R (Φ ⋙ G ⋙ e) ((e.obj X)⟦i⟧)).obj (ModuleCat.of R R)) =
        if i = 0 then 1 else 0)
    (hm : (∀ g : X ⟶ G.obj (Φ.obj (ModuleCat.of R (R ⧸ m))), e.map g = 0) →
      ∀ g : e.obj X ⟶ e.obj (G.obj (Φ.obj (ModuleCat.of R (R ⧸ m)))), g = 0) :
    e.homBijectiveFrom X (G.obj (Φ.obj (ModuleCat.of R (R ⧸ m)))) := by
  refine (homBijectiveFrom_iff e).2 fun i => ?_
  let V := ModuleCat.of R (R ⧸ m)
  let F := ((mapHom R (Φ ⋙ G) (X⟦i⟧) e).app V).hom
  change Function.Bijective F
  obtain ⟨a⟩ := nonempty_homFunctor_equiv R (Φ ⋙ G ⋙ e) ((e.commShiftIso i).app X) V
  obtain ⟨b⟩ := nonempty_hom_fun_equiv Φ adj l hl hl' (V := V) (.refl _ _) i
  obtain ⟨c⟩ := nonempty_equiv_fun_finrank hδ Φ h₀ hΦ (G ⋙ e) h hfin i m
  rw [hn i] at c
  let c' : (homFunctor R ((Φ ⋙ G) ⋙ e) (e.obj (X⟦i⟧))).obj V ≃ₗ[R]
    (Fin (if i = 0 then 1 else 0) → R ⧸ m) := a ≪≫ₗ c
  by_cases hi : i = 0
  · subst hi
    let d := LinearEquiv.funUnique (Fin 1) R (R ⧸ m)
    have : IsSimpleModule R (R ⧸ m) := isSimpleModule_iff_isCoatom.2 ‹m.IsMaximal›.out
    have := IsSimpleModule.congr (b ≪≫ₗ d)
    have := IsSimpleModule.congr (c' ≪≫ₗ d)
    refine LinearMap.bijective_of_ne_zero fun hF => ?_
    have := IsSimpleModule.nontrivial R ((homFunctor R ((Φ ⋙ G) ⋙ e) (e.obj (X⟦(0 : ℤ)⟧))).obj V)
    obtain ⟨y, hy⟩ := exists_ne (0 : (homFunctor R ((Φ ⋙ G) ⋙ e) (e.obj (X⟦(0 : ℤ)⟧))).obj V)
    let s := (shiftFunctorZero D ℤ).app X
    refine hy ((cancel_epi (e.map s.inv)).1 ((hm (fun g => ?_) _).trans comp_zero.symm))
    refine (cancel_epi (e.map s.hom)).1 ?_
    rw [← e.map_comp, comp_zero]
    exact LinearMap.congr_fun hF (s.hom ≫ g)
  · have : Subsingleton (Fin (if i = 0 then 1 else 0) → R ⧸ m) := by
      rw [if_neg hi]
      infer_instance
    have := b.injective.subsingleton
    have := c'.injective.subsingleton
    exact ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end SatakeTheory.MainEquivalence
