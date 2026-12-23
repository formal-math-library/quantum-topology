import Canon.CategoryTheory.Linear.Semisimple
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.BoundaryExtension
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.IntersectionCohomologySystemSimple
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.SemisimpleLevel

/-!
# Intersection cohomology modules in a semisimple Satake category extend from their open part

At the levels the extensions of the modules `IC_m` from the complement of the boundary of their
cell form a stable system, as extension from an open commutes with closed pushforward, and `IC_m`
maps to it. When the Satake category is semisimple this map has a retraction, so at a high level,
hence at every level of `t^m`, the module `IC_m` is its extension.

## Main results

* `LanglandsSatake.bijective_restriction_of_isSemisimpleCategory`
-/

universe w u v u'

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement SatakePackage.LanglandsStatement Opposite TopologicalSpace

namespace SatakePackage.LanglandsSatake

open SatakePackage

section Generic

section Retraction

/-- A non-zero map to a semisimple object has a retraction when every non-zero map from its source
to a simple object is invertible. -/
theorem exists_retraction_of_isSemisimpleObject {C : Type*} [Category* C] [Preadditive C] {B E : C}
    (hE : IsSemisimpleObject E) {u : B ⟶ E} (hu : u ≠ 0)
    (h : ∀ (S : C) [Simple S] (g : B ⟶ S), g ≠ 0 → IsIso g) : ∃ r : E ⟶ B, u ≫ r = 𝟙 B := by
  obtain ⟨s, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := hE
  obtain ⟨j, hj⟩ : ∃ j, u ≫ e.inv ≫ c.π j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu
    calc u = u ≫ e.inv ≫ (∑ j, c.π j ≫ c.ι j) ≫ e.hom := by
          rw [show ∑ j, c.π j ≫ c.ι j = 𝟙 c.pt from IsBilimit.total hc, Category.id_comp,
            e.inv_hom_id, Category.comp_id]
      _ = 0 := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [reassoc_of% (hall j), zero_comp]
  have := hS j
  have := h (S j) _ hj
  exact ⟨e.inv ≫ c.π j ≫ inv (u ≫ e.inv ≫ c.π j), by
    rw [← IsIso.hom_inv_id (u ≫ e.inv ≫ c.π j)]
    simp only [Category.assoc]⟩

/-- The image of an extension is the extension of the image, compatibly with the units. -/
theorem exists_iso_unit_comm {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {T : D ⥤ D}
    {ε : 𝟭 D ⟶ T} {b e : C} {b' : D} {η : b ⟶ e} (i : G.obj b ≅ b')
    (h₁ : IsIso (T.map (G.map η))) (h₂ : IsIso (ε.app (G.obj e))) :
    ∃ φ : G.obj e ≅ T.obj b', G.map η ≫ φ.hom = i.hom ≫ ε.app b' := by
  refine ⟨@asIso _ _ _ _ _ h₂ ≪≫ (@asIso _ _ _ _ _ h₁).symm ≪≫ T.mapIso i, ?_⟩
  have h1 := ε.naturality (G.map η)
  have h2 := ε.naturality i.hom
  dsimp only [Functor.id_map] at h1 h2
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Functor.mapIso_hom]
  rw [reassoc_of% h1, IsIso.hom_inv_id_assoc]
  exact h2.symm

end Retraction

section SystemPart

open StableSystem

variable {R : Type w} [CommRing R] {C : ℕ → Type u'} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] [∀ n, (F n).Full] [∀ n, (F n).Faithful]

/-- Let `B` be a system all of whose non-zero maps to simple systems are invertible. A map from `B`
to a semisimple system is invertible from a level on where it is not zero, if it is so wherever it
has a retraction. -/
theorem isIso_of_isSemisimpleObject {P : ObjectProperty (StableSystemCat R F)}
    {B : P.FullSubcategory} {N : ℕ} (hB : start B.obj ≤ N) {e : ∀ n, C n}
    {η : ∀ n, StableSystem.obj B.obj n ⟶ e n} {φ : ∀ n, N ≤ n → ((F n).obj (e n) ≅ e (n + 1))}
    (hφ : ∀ n (hn : N ≤ n), (F n).map (η n) ≫ (φ n hn).hom =
      (B.obj.iso n (hB.trans hn)).hom ≫ η (n + 1)) (hE : P ⟨e, N, φ⟩)
    (hss : IsSemisimpleObject (⟨⟨e, N, φ⟩, hE⟩ : P.FullSubcategory))
    (hS : ∀ (S : P.FullSubcategory) [Simple S] (g : B ⟶ S), g ≠ 0 → IsIso g) (h0 : η N ≠ 0)
    (hret : ∀ n (r : e n ⟶ StableSystem.obj B.obj n), η n ≫ r = 𝟙 _ → IsIso (η n)) :
    IsIso (η N) := by
  let E : P.FullSubcategory := ⟨⟨e, N, φ⟩, hE⟩
  let f : compatibleFamilies R B.obj E.obj := ⟨η, N, fun n hn _ _ => hφ n hn⟩
  have hfc : CompatibleFrom B.obj E.obj N f.1 := fun n hn _ _ => hφ n hn
  let u : B ⟶ E := ObjectProperty.homMk (StableSystemCat.germ f)
  have hu : u ≠ 0 := fun h => StableSystemCat.germ_ne_zero (R := R) (A := B.obj) (B := E.obj) hB
    le_rfl hfc h0 (congrArg (fun q => q.hom) h)
  obtain ⟨r, hur⟩ := exists_retraction_of_isSemisimpleObject hss hu hS
  obtain ⟨a, ha⟩ := StableSystemCat.exists_eq_extendHom r.hom
  have htop : IsIso (η (N + a)) := by
    have hBa : start B.obj ≤ N + a := hB.trans (Nat.le_add_right _ _)
    have hEa : start E.obj ≤ N + a := Nat.le_add_right N a
    obtain ⟨r', hr'⟩ := ha (N + a) (Nat.le_add_left _ _) hEa hBa
    refine hret _ r' ?_
    refine StableSystemCat.extendHom_injective (R := R) hBa hBa ?_
    rw [← StableSystemCat.extendHom_comp hBa hEa hBa, StableSystemCat.extendHom_id, ← hr',
      ← StableSystemCat.germ_eq_extendHom hBa hEa fun n hn => hfc n (by omega)]
    exact congrArg (fun q => q.hom) hur
  have hall : ∀ i n, N ≤ n → n + i = N + a → IsIso (η n) := fun i => by
    induction i with
    | zero => intro n _ h; obtain rfl : n = N + a := by omega
              exact htop
    | succ i ih =>
      intro n hn h
      have := ih (n + 1) (by omega) (by omega)
      have : IsIso ((F n).map (η n)) := by
        rw [show (F n).map (η n) = ((B.obj.iso n (hB.trans hn)).hom ≫ η (n + 1)) ≫
          (φ n hn).inv by rw [← hφ n hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]]
        infer_instance
      exact isIso_of_fully_faithful (F n) (η n)
  exact hall a N le_rfl rfl

end SystemPart

section Space

variable {X : AlgebraicGeometry.Scheme.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {W : X.Opens}

/-- Extension from an open inverts the maps invertible over it. -/
theorem isIso_extendFromOpen_map {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    [IsIso ((SheafOfModules.overFunctor R W).map f)] :
    IsIso ((extendFromOpen W R).map f) := by
  let F := SheafOfModules.overFunctor R W
  let η := extendFromOpenUnit W R
  have : IsIso (F.map (η.app M)) := isIso_over_extendFromOpenUnit
  have : IsIso (F.map (η.app N)) := isIso_over_extendFromOpenUnit
  have : IsIso (F.map ((extendFromOpen W R).map f)) := by
    refine IsIso.of_isIso_fac_left (f := F.map (η.app M))
      (h := F.map f ≫ F.map (η.app N)) ?_
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (η.naturality f).symm
  exact isIso_of_isIso_over (bijective_restriction_extendFromOpen W)
    (bijective_restriction_extendFromOpen W) _

end Space

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

/-- Closed pushforward keeps vanishing on an open. -/
theorem isZero_over_pushforwardDModule {W : Y.left.Opens} {W' : X.left.Opens}
    (h : g.left ⁻¹ᵁ W = W') {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsZero (M.over W')) : IsZero (((pushforwardDModule g).obj M).over W) := by
  have hM' := (SheafOfModules.isZero_over_iff _).1 hM
  subst h
  exact (SheafOfModules.isZero_over_iff _).2 ((isZeroOn_pushforwardDModule_iff g _).2 hM')

/-- Closed pushforward keeps being invertible over an open. -/
theorem isIso_over_pushforwardDModule {W : Y.left.Opens} {W' : X.left.Opens}
    (h : g.left ⁻¹ᵁ W = W') {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N)
    (hf : IsIso ((SheafOfModules.overFunctor (differentialOperatorSheaf X) W').map f)) :
    IsIso ((SheafOfModules.overFunctor (differentialOperatorSheaf Y) W).map
      ((pushforwardDModule g).map f)) := by
  let G := pushforwardDModule g
  let F := SheafOfModules.overFunctor (differentialOperatorSheaf X) W'
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion g
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion g
  have := F.map_mono (kernel.ι f)
  have := F.map_epi (cokernel.π f)
  have hk : IsZero (F.obj (kernel f)) := by
    refine (IsZero.iff_id_eq_zero _).2 ((cancel_mono (F.map (kernel.ι f))).1 ?_)
    rw [zero_comp, Category.id_comp, ← cancel_mono (F.map f), ← F.map_comp, kernel.condition,
      F.map_zero, zero_comp]
  have hc : IsZero (F.obj (cokernel f)) := by
    refine (IsZero.iff_id_eq_zero _).2 ((cancel_epi (F.map (cokernel.π f))).1 ?_)
    rw [comp_zero, Category.comp_id, ← cancel_epi (F.map f), ← F.map_comp, cokernel.condition,
      F.map_zero, comp_zero]
  let F' := SheafOfModules.overFunctor (differentialOperatorSheaf Y) W
  exact isIso_over_of_isZero (G.map f)
    ((isZero_over_pushforwardDModule g h hk).of_iso (F'.mapIso (PreservesKernel.iso G f).symm))
    ((isZero_over_pushforwardDModule g h hc).of_iso (F'.mapIso (PreservesCokernel.iso G f).symm))

theorem bijective_restriction_pushforwardDModule_of_eq {W : Y.left.Opens} [QuasiCompact W.ι]
    {W' : X.left.Opens} (h : g.left ⁻¹ᵁ W = W')
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    (hbij : ∀ V : X.left.Opens, Function.Bijective
      (M.val.map (homOfLE (inf_le_left : V ⊓ W' ≤ V)).op)) (V : Y.left.Opens) :
    Function.Bijective (((pushforwardDModule g).obj M).val.map
      (homOfLE (inf_le_left : V ⊓ W ≤ V)).op) := by
  subst h
  exact bijective_restriction_pushforwardDModule g W hM hbij V

/-- Closed pushforward of an extension from `g⁻¹ W` is an extension from `W`: the map of the
extension is invertible over `W` and the pushforward is determined there. -/
theorem isIso_over_and_isIso_unit_pushforward {W : Y.left.Opens} [QuasiCompact W.ι]
    {W' : X.left.Opens} [QuasiCompact W'.ι] (h : g.left ⁻¹ᵁ W = W')
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M) :
    IsIso ((SheafOfModules.overFunctor (differentialOperatorSheaf Y) W).map
      ((pushforwardDModule g).map
        ((extendFromOpenUnit W' (differentialOperatorSheaf X)).app M))) ∧
    IsIso ((extendFromOpenUnit W (differentialOperatorSheaf Y)).app
      ((pushforwardDModule g).obj ((extendFromOpen W' (differentialOperatorSheaf X)).obj M))) :=
  ⟨isIso_over_pushforwardDModule g h _ isIso_over_extendFromOpenUnit,
    isIso_unit_of_bijective_restriction (bijective_restriction_pushforwardDModule_of_eq g h
      (isQuasicoherentDModule_extendFromOpen_of_quasiCompact W' hM)
      (bijective_restriction_extendFromOpen W'))⟩

end Generic

attribute [local instance] LanglandsStatement.MatrixRealisation.smooth_latticeAmbient
  LanglandsStatement.MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

/-- The complement of the boundary of a Schubert cell. -/
abbrev offBoundary (n : ℕ) (m : X →+ ℤ) : (ρ.latticeAmbient n k).left.Opens :=
  ⟨(closure (closure (ρ.schubertCell P n m) \ ρ.schubertCell P n m))ᶜ,
    isClosed_closure.isOpen_compl⟩

include hG

/-- The complement of the boundary at a level is the preimage of that at the next one. -/
theorem preimage_offBoundary {n : ℕ} {m : X →+ ℤ} (hb : ρ.IsBounded n (P.loopPoint m)) :
    (ρ.ambientInclusion n k).left ⁻¹ᵁ offBoundary P ρ (n + 1) m = offBoundary P ρ n m := by
  have := ρ.isClosedImmersion_ambientInclusion n k
  have hemb := (ρ.ambientInclusion n k).left.isClosedEmbedding
  refine Opens.ext ?_
  rw [Scheme.Hom.coe_preimage, Opens.coe_mk, Opens.coe_mk, ρ.schubertCell_succ hG P hb,
      hemb.closure_image_eq,
    ← Set.image_sdiff hemb.injective, hemb.closure_image_eq, Set.preimage_compl,
    Set.preimage_image_eq _ hemb.injective]

omit hG in
/-- The extension of a module from the complement of the boundary of a cell. -/
def boundaryExtension (m : X →+ ℤ) {n : ℕ}
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)) :=
  (extendFromOpen (offBoundary P ρ n m) (differentialOperatorSheaf (ρ.latticeAmbient n k))).obj M

omit hG in
/-- The map of a module to its extension. -/
def toBoundaryExtension (m : X →+ ℤ) {n : ℕ}
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) :
    M ⟶ boundaryExtension P ρ m M :=
  (extendFromOpenUnit (offBoundary P ρ n m)
    (differentialOperatorSheaf (ρ.latticeAmbient n k))).app M

theorem exists_iso_toBoundaryExtension {m : X →+ ℤ} {n : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hM : ρ.IsIntersectionCohomology P n m M)
    {M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (n + 1) k))}
    (i : (pushforwardDModule (ρ.ambientInclusion n k)).obj M ≅ M') :
    ∃ φ : (pushforwardDModule (ρ.ambientInclusion n k)).obj (boundaryExtension P ρ m M) ≅
        boundaryExtension P ρ m M',
      (pushforwardDModule (ρ.ambientInclusion n k)).map (toBoundaryExtension P ρ m M) ≫ φ.hom =
        i.hom ≫ toBoundaryExtension P ρ m M' := by
  have : ∀ n, IsNoetherian (ρ.latticeAmbient n k).left := fun n => by
    have : IsLocallyNoetherian (ρ.latticeAmbient n k).left :=
      LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient n k).hom
    have : CompactSpace (ρ.latticeAmbient n k).left :=
      QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient n k).hom
    exact { }
  have := ρ.isClosedImmersion_ambientInclusion n k
  have hstep := isIso_over_and_isIso_unit_pushforward (ρ.ambientInclusion n k)
    (preimage_offBoundary hG P ρ hM.1) hM.2.isHolonomic.isQuasicoherent
  exact exists_iso_unit_comm (pushforwardDModule (ρ.ambientInclusion n k)) i
    (@isIso_extendFromOpen_map _ _ _ _ _ _ hstep.1) hstep.2

theorem toBoundaryExtension_ne_zero {m : X →+ ℤ} (hm : P.IsDominant m) {n : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hM : ρ.IsIntersectionCohomology P n m M) : toBoundaryExtension P ρ m M ≠ 0 := fun h0 => by
  obtain ⟨hq, hs⟩ := MatrixRealisation.IsIntersectionCohomology.isSimpleDModule hG P ρ hm hM
  refine Simple.not_isZero (⟨_, hq⟩ : DModule _) ((IsZero.iff_id_eq_zero _).2
    (ObjectProperty.hom_ext _ ?_))
  exact (hM.2.eq_zero hq ((SheafOfModules.isZero_over_iff _).1 (isZero_over_of_unit_eq_zero h0))).1
    (𝟙 _)

/-- **In a semisimple Satake category `IC_m` extends from the complement of the boundary**: its
sections over an open are those over the part of the open off the boundary. -/
theorem bijective_restriction_of_isSemisimpleCategory
    (hss : IsSemisimpleCategory (ρ.SatakeCategory P)) {m : X →+ ℤ} (hm : P.IsDominant m)
    {N : ℕ} {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N m A) (V : (ρ.latticeAmbient N k).left.Opens) :
    Function.Bijective
      (A.val.map (homOfLE (inf_le_left : V ⊓ offBoundary P ρ N m ≤ V)).op) := by
  have : ∀ n, IsClosedImmersion (ρ.ambientInclusion n k).left := fun n =>
    ρ.isClosedImmersion_ambientInclusion n k
  have : ∀ n, (pushforwardDModule (ρ.ambientInclusion n k)).Faithful := fun n =>
    ⟨fun {_ _} _ _ h => (bijective_map_pushforwardDModule _ _ _).1 h⟩
  have : ∀ n, (pushforwardDModule (ρ.ambientInclusion n k)).Full := fun n =>
    ⟨fun {_ _} f => (bijective_map_pushforwardDModule _ _ _).2 f⟩
  obtain ⟨B, hBs, hB⟩ := ρ.exists_isIntersectionCohomology_stableFrom hG P hm hA.1
  have hφ := fun n (hn : N ≤ n) => exists_iso_toBoundaryExtension hG P ρ (hB n hn)
    (B.obj.iso n (hBs.trans hn))
  choose φ hφ using hφ
  have hη := isIso_of_isSemisimpleObject hBs (P := ρ.IsSatakeSystem P) hφ
    ⟨N, fun n hn => isSatakeModule_extendFromOpen hG P ρ hm (hB n hn)⟩ (hss.isSemisimpleObject _)
    (fun S _ g hg => by
      obtain ⟨l, hl, hSl⟩ := ρ.exists_isIntersectionCohomologySystem_of_simple hG P S
      exact MatrixRealisation.isIso_of_ne_zero_intersectionCohomologySystem hG P ρ hm hl
        ⟨N, hB⟩ hSl hg)
    (toBoundaryExtension_ne_zero hG P ρ hm (hB N le_rfl))
    fun n r hr => isIso_unit_of_retraction (r := r) hr
  obtain ⟨i⟩ := MatrixRealisation.IsIntersectionCohomology.nonempty_iso hG P ρ hm hA (hB N le_rfl)
  exact @bijective_restriction_of_isIso_unit _ _ _ A ((NatTrans.isIso_app_iff_of_iso _ i).2 hη) V

end SatakePackage.LanglandsSatake

end
