import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.BundleEndomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.HeartSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Crystals of maps from a vector bundle to a module

Let `S` be affine, `N` a module on `S` and `T` a power of the de Rham prestack of a smooth proper
connected curve.  The sheaf on `T` of the maps from a vector bundle on `S × T` to `N` is in degree
zero, and its restrictions to the diagonals of `T` are in degrees at least zero.  In particular this
holds for the maps from a power of a vector bundle on `B` along an affine family of `B`-local
systems.  If the family is trivial at a point of the curve, the value at that point of the universal
map comes from the point.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.CoarseFunctor.connectiveHo_of_couniversal_bundle`,
  `SatakeTheory.CoarseFunctor.subsingleton_hom_of_couniversal_bundle`: the degrees.
* `SatakeTheory.CoarseFunctor.exists_moduleCrystal`: families of local systems.
-/

universe u

open CategoryTheory CategoryTheory.Pretriangulated Simplicial Opposite SSet AlgebraicGeometry
  DerivedGeometry InfinityCat LanglandsTheory LanglandsStatement LanglandsSpectral
  DerivedGeometry.Prestack SatakeTheory.Tori
open CategoryTheory.Triangulated (TStructure)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- An object with one map from every suspension of an object in degrees at most zero is in degrees
at least zero. -/
theorem isGE_zero_of_isSuspension {C : SSet.{u}} {hC : IsStableCategory C}
    (t : TStructure (StableHomotopy hC)) {A : StableHomotopy hC}
    (h : ∀ x y : C _⦋0⦌, t.le 0 (hoObj x : StableHomotopy hC) → InfinityCat.IsSuspension C x y →
      Subsingleton ((hoObj y : StableHomotopy hC) ⟶ A)) : t.IsGE A 0 := by
  rw [t.isGE_iff_orthogonal (-1) 0 (by simp)]
  intro Y f _
  let Z : StableHomotopy hC := Y⟦(-1 : ℤ)⟧
  obtain ⟨y, hy⟩ := InfinityCat.exists_isSuspension hC Z.as.as
  let _ := hoPreadditive hC
  let _ := suspensionHasShift hC
  obtain ⟨i⟩ := nonempty_shift_iso_of_isSuspension (suspensionShiftIso hC) hy
  have j : Z⟦(1 : ℤ)⟧ ≅ (hoObj y : StableHomotopy hC) := i
  exact ((Iso.homCongr (j.symm ≪≫ (shiftFunctorCompIsoId (StableHomotopy hC) (-1 : ℤ) 1
    (by simp)).app Y) (Iso.refl A)).subsingleton_congr.1
      (h _ y (t.isLE_shift Y (-1) (-1) 0 (by simp)).le hy)).allEq f 0

section General

variable {C D : Type*} [Category* C] [Category* D]

/-- An arrow through which maps factor at most once, on maps from shifts. -/
theorem subsingleton_hom_shift_of_injective [HasShift C ℤ] [HasShift D ℤ] (G : C ⥤ D)
    [G.CommShift ℤ] {A : C} {M : D} {a : G.obj A ⟶ M}
    (ha : ∀ Z, Function.Injective fun f : Z ⟶ A => G.map f ≫ a) {Z : C} {n : ℤ}
    (h : Subsingleton ((G.obj Z)⟦n⟧ ⟶ M)) : Subsingleton (Z⟦n⟧ ⟶ A) :=
  have : Subsingleton (G.obj (Z⟦n⟧) ⟶ M) :=
    (((G.commShiftIso n).app Z).homCongr (Iso.refl M)).subsingleton_congr.2 h
  (ha _).subsingleton

/-- Couniversal arrows for isomorphic functors. -/
theorem bijective_map_comp_of_natIso {F G : C ⥤ D} (φ : F ≅ G) {A : C} {M : D} {e : G.obj A ⟶ M}
    (he : ∀ Z, Function.Bijective fun g : Z ⟶ A => G.map g ≫ e) (Z : C) :
    Function.Bijective fun g : Z ⟶ A => F.map g ≫ φ.hom.app A ≫ e := by
  refine (congrArg Function.Bijective (funext fun g => ?_)).mpr
    ((φ.app Z).symm.homFromEquiv.bijective.comp (he Z))
  simp

/-- Arrows to the target of a couniversal arrow. -/
theorem exists_mk_eq_of_couniversal {L : C ⥤ D} {A : C} {M : D} {a : L.obj A ⟶ M}
    (ha : ∀ Z, Function.Bijective fun g : Z ⟶ A => L.map g ≫ a) {P Q : D} (q : P ⟶ Q) {Z : C}
    (hP : P = L.obj Z) (hQ : Q = M) : ∃ g : Z ⟶ A, Arrow.mk q = Arrow.mk (L.map g ≫ a) := by
  subst hP hQ
  obtain ⟨g, hg⟩ := (ha Z).2 q
  exact ⟨g, congrArg _ hg.symm⟩

end General

/-- Families of local systems that are trivial at a point, on constant tuples. -/
theorem atPoint_map_restrictToTuple {k : Type u} [CommRing k] [Algebra ℚ k]
    {X : Over (Spec (CommRingCat.of k))} {B S : Prestack k} {J J' : Type u}
    {x : point k ⟶ tuplesDeRham X J'} {f : S ⟶ localSystems X B}
    {o : point k ⟶ spreadPrestack X B J'}
    (hf : f ≫ atPoint _ x ≫ restrictToTuple X B J' = toPoint S ≫ o) (φ : J → J') :
    atPoint S (x ≫ tuplesDiagonal X φ) ≫ prod.map f (𝟙 _) ≫ restrictToTuple X B J =
      toPoint S ≫ o ≫ spreadDiagonal X B φ := by
  have h : atPoint S (x ≫ tuplesDiagonal X φ) ≫ prod.map f (𝟙 _) =
      (f ≫ atPoint _ x) ≫ tupleChange X B φ :=
    (atPoint_map _ _ f).trans ((congrArg (f ≫ ·) (atPoint_tupleChange B x _).symm).trans
      (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (restrictToTuple_spreadDiagonal X B _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).trans hf)).trans
        (Category.assoc _ _ _))))))

variable {k : Type u} [Field k] [CharZero k] {S T : Prestack k}
  {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)

include hw

/-- **The maps from a dualisable sheaf** over the product with an affine form a sheaf. -/
theorem exists_couniversal_prodSnd {c : SheafClasses (prod S T)}
    (hc : c ∈ dualisableClasses (prod S T)) (M : qcohHo.obj (op (prod S T))) :
    ∃ (A : qcohHo.obj (op T)) (e : (sheafPullback (prod.snd S T) ⋙ tensorClass c).obj A ⟶ M),
      ∀ Z, Function.Bijective fun g : Z ⟶ A =>
        (sheafPullback (prod.snd S T) ⋙ tensorClass c).map g ≫ e := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints T
  obtain ⟨_, adj, -⟩ := exists_affinePushforward (prod.snd S T)
    (leftFibrations_dgPointsMap_prodSnd S _)
    (LanglandsTheory.isAffineMorphism_dgPointsMap_prodSnd hw _)
    (isStableCategory_qcoh T).quasicategory (isStableCategory_qcoh _).quasicategory
  obtain ⟨_, ⟨adj'⟩⟩ := exists_adjunction_tensorClass hc
  have h : sheafPullback (prod.snd S T) ⊣ _ := adj.homotopyCategoryAdjunction
  have h := h.comp adj'
  exact ⟨_, h.counit.app M, fun Z => (h.homEquiv Z M).symm.bijective⟩

variable {N : qcohHo.obj (op S)}

/-- The restriction of the sheaf of maps from a vector bundle to a module on an affine. -/
theorem exists_restrict_couniversal_bundle {c : SheafClasses (prod S T)}
    (hc : c ∈ bundleClasses (prod S T)) {A : qcohHo.obj (op T)}
    {e : (sheafPullback (prod.snd S T) ⋙ tensorClass c).obj A ⟶
      (sheafPullback (prod.fst S T)).obj N}
    (he : ∀ Z, Function.Bijective fun g : Z ⟶ A =>
      (sheafPullback (prod.snd S T) ⋙ tensorClass c).map g ≫ e) {D : Prestack k} {s : D ⟶ T}
    (hs : SSet.leftFibrations s.hom.left) :
    ∃ c' ∈ bundleClasses (prod S D), ∃ e' : (sheafPullback (prod.snd S D) ⋙ tensorClass c').obj
        ((sheafPullback s).obj A) ⟶ (sheafPullback (prod.fst S D)).obj N,
      ∀ Z, Function.Bijective fun g : Z ⟶ (sheafPullback s).obj A =>
        (sheafPullback (prod.snd S D) ⋙ tensorClass c').map g ≫ e' := by
  have key {F : qcohHo.obj (op S) ⥤ qcohHo.obj (op S)} (h : F = 𝟭 _) (Z) :
      Function.Bijective fun g : Z ⟶ N => F.map g ≫ eqToHom (Functor.congr_obj h N) := by
    subst h
    exact (congrArg Function.Bijective (funext fun g => Category.comp_id g)).mpr
      Function.bijective_id
  exact exists_couniversal_bundle hw (isPerfectArtinStack_of_isStronglyInitial hw).1.2.1 _
    (key (sheafPullback_id S)) hc e he hs

variable (hN : ∀ a, ∀ n : ℤ, n ≠ 0 → ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes n)

include hN

/-- The sheaf of maps from a vector bundle to a module on an affine is connective. -/
theorem connectiveHo_of_couniversal_bundle {c : SheafClasses (prod S T)}
    (hc : c ∈ bundleClasses (prod S T)) {A : qcohHo.obj (op T)}
    {e : (sheafPullback (prod.snd S T) ⋙ tensorClass c).obj A ⟶
      (sheafPullback (prod.fst S T)).obj N}
    (he : ∀ Z, Function.Bijective fun g : Z ⟶ A =>
      (sheafPullback (prod.snd S T) ⋙ tensorClass c).map g ≫ e) : connectiveHo _ A := by
  obtain ⟨c', hc', ⟨adj⟩⟩ := exists_adjunction_bundle hc
  refine connectiveHo_of_couniversal (leftFibrations_dgPointsMap_prodSnd S _)
    (LanglandsTheory.isAffineMorphism_dgPointsMap_prodSnd hw _) (a := adj.homEquiv _ _ e)
    (fun M => ?_)
    (connectiveHo_tensorClass hc' (connectiveHo_pullback _ (connectiveHo_of_value hw
      fun a n hn => hN a n hn.ne)))
  exact (congrArg Function.Bijective (funext fun f => adj.homEquiv_naturality_left _ _)).mp
    ((adj.homEquiv _ _).bijective.comp (he M))

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [ConnectedSpace X.left]

/-- The sheaf of maps from a connective dualisable sheaf to a module on an affine has one map from
every suspension of a connective sheaf. -/
theorem subsingleton_hom_of_couniversal_bundle {K : Type u} [Finite K] [Nonempty K]
    {c : SheafClasses (prod S (tuplesDeRham X K))} (hc : c ∈ connectiveClasses _)
    {A : qcohHo.obj (op (tuplesDeRham X K))}
    {e : (sheafPullback (prod.snd S (tuplesDeRham X K)) ⋙ tensorClass c).obj A ⟶
      (sheafPullback (prod.fst S (tuplesDeRham X K))).obj N}
    (he : ∀ Z, Function.Bijective fun g : Z ⟶ A =>
      (sheafPullback (prod.snd S (tuplesDeRham X K)) ⋙ tensorClass c).map g ≫ e)
    {x y : (QCoh (tuplesDeRham X K) : SSet.{u + 1}) _⦋0⦌} (hx : connectiveHo _ (hoObj x))
    (hxy : InfinityCat.IsSuspension (QCoh (tuplesDeRham X K) : SSet.{u + 1}) x y) :
    Subsingleton ((hoObj y : qcohHo.obj (op (tuplesDeRham X K))) ⟶ A) := by
  obtain ⟨iH, _, _, _, _, _, -, -, _, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨_⟩ := exists_commShift_tensorClass hψ c
  let Z : qcohHo.obj (op (tuplesDeRham X K)) := hoObj x
  obtain ⟨i⟩ : Nonempty (Z⟦(1 : ℤ)⟧ ≅ (hoObj y : qcohHo.obj (op (tuplesDeRham X K)))) := by
    let _ : HasShift (hoFunctor.obj (QCoh (tuplesDeRham X K) : SSet.{u + 1})) ℤ := iH _
    exact nonempty_shift_iso_of_isSuspension (hψ _).choose hxy
  exact (i.homCongr (Iso.refl A)).subsingleton_congr.1 (subsingleton_hom_shift_of_injective
    (sheafPullback (prod.snd S (tuplesDeRham X K)) ⋙ tensorClass c) (fun Z => (he Z).1)
      (subsingleton_hom_shift_pullback hψ hw hN
        (connectiveHo_tensorClass hc (connectiveHo_pullback (prod.snd S (tuplesDeRham X K)) hx))))

/-- **The crystal of maps from a vector bundle to a module** on an affine family of local systems
that is trivial at a point: the universal map, which at the point comes from a map `ρ` over the
ground field, and the degrees of the crystal and of its restrictions to diagonals. -/
theorem exists_moduleCrystal {t : ∀ (K : Type u) [Finite K], TStructure
      (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X K)))}
    (ht : ∀ (K : Type u) [Finite K] Z, (t K).le 0 Z ↔ connectiveHo _ Z)
    {B : Prestack k} {c₀ : SheafClasses B} (hc₀ : c₀ ∈ bundleClasses B)
    {J J' : Type u} [Fintype J] [Nonempty J] {x : point k ⟶ tuplesDeRham X J'}
    {f : S ⟶ localSystems X B} {o : point k ⟶ spreadPrestack X B J'}
    (hf : f ≫ atPoint _ x ≫ restrictToTuple X B J' = toPoint S ≫ o)
    {N₀ : StableHomotopy (isStableCategory_qcoh (point k))}
    {ε : (sheafPullback (toPoint S)).obj N₀ ⟶ N}
    (hε : ∀ Z, Function.Bijective fun g : Z ⟶ N₀ => (sheafPullback (toPoint S)).map g ≫ ε)
    (φ : J → J') :
    ∃ (A : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X J)))
      (e : (sheafPullback (prod.map f (𝟙 _))).obj ((sheafPullback (restrictToTuple X B J)).obj
        ((spreadFunctor X fun _ => c₀).obj A)) ⟶ (sheafPullback (prod.fst S _)).obj N)
      (ρ : (hoPull (o ≫ spreadDiagonal X B φ)).obj ((spreadFunctor X fun _ => c₀).obj A) ⟶ N₀),
      (∀ Z, Function.Bijective fun g : Z ⟶ A => (sheafPullback (prod.map f (𝟙 _))).map
        ((sheafPullback (restrictToTuple X B J)).map ((spreadFunctor X fun _ => c₀).map g)) ≫ e) ∧
      Arrow.mk ((sheafPullback (atPoint S (x ≫ tuplesDiagonal X φ))).map e) =
        Arrow.mk ((sheafPullback (toPoint S)).map ρ ≫ ε) ∧
      (t J).IsLE A 0 ∧ ∀ {K : Type u} [Finite K] [Nonempty K] (ψ : J → K),
        (t K).IsGE ((hoPull (tuplesDiagonal X ψ)).obj A) 0 := by
  let m : prod S (tuplesDeRham X J) ⟶ spreadPrestack X B J :=
    prod.map f (𝟙 _) ≫ restrictToTuple X B J
  have hc := pullbackClass_mem_bundleClasses m (spreadClass_mem_bundleClasses X fun _ : J => hc₀)
  obtain ⟨A, e, he⟩ := exists_couniversal_prodSnd hw (bundleClasses_le _ hc)
    ((sheafPullback (prod.fst S (tuplesDeRham X J))).obj N)
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso m (spreadClass X fun _ : J => c₀)
  have h₁ : sheafPullback (spreadProj X B J) ⋙ sheafPullback m =
      sheafPullback (prod.snd S (tuplesDeRham X J)) :=
    (sheafPullback_comp _ _).symm.trans (congrArg sheafPullback ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (restrictToTuple_comp_spreadProj X B J)).trans
        ((prod.map_snd _ _).trans (Category.comp_id _)))))
  let θ : (spreadFunctor X fun _ : J => c₀) ⋙ sheafPullback (restrictToTuple X B J) ⋙
      sheafPullback (prod.map f (𝟙 _)) ≅ sheafPullback (prod.snd S (tuplesDeRham X J)) ⋙
        tensorClass (pullbackClass m (spreadClass X fun _ : J => c₀)) :=
    Functor.isoWhiskerLeft _ (eqToIso (sheafPullback_comp _ _).symm) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ κ ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (eqToIso h₁) _
  let y := atPoint S (x ≫ tuplesDiagonal X φ)
  have h₂ : sheafPullback (restrictToTuple X B J) ⋙ sheafPullback (prod.map f (𝟙 _)) ⋙
      sheafPullback y = sheafPullback (o ≫ spreadDiagonal X B φ) ⋙ sheafPullback (toPoint S) :=
    (congrArg (_ ⋙ ·) (sheafPullback_comp _ _).symm).trans ((sheafPullback_comp _ _).symm.trans
      ((congrArg sheafPullback ((Category.assoc _ _ _).trans
        (atPoint_map_restrictToTuple hf φ))).trans (sheafPullback_comp _ _)))
  have h₃ : sheafPullback (prod.fst S (tuplesDeRham X J)) ⋙ sheafPullback y = 𝟭 _ :=
    (sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback (prod.lift_fst _ _)).trans
      (sheafPullback_id S))
  obtain ⟨ρ, hρ⟩ := exists_mk_eq_of_couniversal hε ((sheafPullback y).map (θ.hom.app A ≫ e))
    (Functor.congr_obj h₂ _) (Functor.congr_obj h₃ N)
  refine ⟨A, θ.hom.app A ≫ e, ρ, bijective_map_comp_of_natIso θ he, hρ,
    ⟨(ht J _).2 (connectiveHo_of_couniversal_bundle hw hN hc he)⟩, fun {K} _ _ ψ => ?_⟩
  obtain ⟨c', hc', e', he'⟩ := exists_restrict_couniversal_bundle hw hc he
    (isDiscreteLeftFibration_tuplesDiagonal X ψ).leftFibrations
  exact isGE_zero_of_isSuspension _ fun x y hx hxy =>
    subsingleton_hom_of_couniversal_bundle hw hN hc'.1 he' ((ht K _).1 hx) hxy

end SatakeTheory.CoarseFunctor

end
