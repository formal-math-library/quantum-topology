import Canon.Lemmas.Supergeometry.Frames
import Canon.Lemmas.Supergeometry.FreeFamily

/-!
# Locally free sheaves

A sheaf of graded modules over the functions on a supermanifold that is free of finite rank near
every point is a family of topological vector spaces: its sections carry the topology of the
coefficients in local frames.

## Main definitions

* `Supermanifold.LocallyFree S`: the sheaves of this kind.
* `Supermanifold.LocallyFree.toModuleSheaf`: their topology.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

/-- A sheaf of graded modules over the functions on `S` that is free of finite rank near every
point. -/
structure LocallyFree (S : Supermanifold.{u}) : Type (u + 1) where
  /-- The sections on an open set. -/
  sections : Opens S.space → Type u
  [addCommGroup : ∀ U, AddCommGroup (sections U)]
  [module : ∀ U, Module (S.functions U) (sections U)]
  [realModule : ∀ U, Module ℝ (sections U)]
  [isScalarTower : ∀ U, IsScalarTower ℝ (S.functions U) (sections U)]
  /-- The grading involution. -/
  parity : ∀ U, sections U →ₗ[ℝ] sections U
  parity_parity : ∀ U x, parity U (parity U x) = x
  parity_smul : ∀ U (a : S.functions U) x,
    parity U (a • x) = (S.functions U).parity a • parity U x
  /-- The restriction of sections. -/
  restrict : ∀ {U V : Opens S.space}, U ≤ V → sections V →ₗ[ℝ] sections U
  restrict_refl : ∀ (U : Opens S.space) x, restrict (le_refl U) x = x
  restrict_restrict : ∀ {U V W : Opens S.space} (h : U ≤ V) (h' : V ≤ W) x,
    restrict h (restrict h' x) = restrict (h.trans h') x
  restrict_smul : ∀ {U V : Opens S.space} (h : U ≤ V) (a : S.functions V) x,
    restrict h (a • x) = S.restrict h a • restrict h x
  restrict_parity : ∀ {U V : Opens S.space} (h : U ≤ V) x,
    restrict h (parity V x) = parity U (restrict h x)
  glue : ∀ {ι : Type u} (U : ι → Opens S.space) (x : ∀ i, sections (U i)),
    (∀ i j, restrict (inf_le_left : U i ⊓ U j ≤ U i) (x i) =
      restrict (inf_le_right : U i ⊓ U j ≤ U j) (x j)) →
      ∃! y : sections (iSup U), ∀ i, restrict (le_iSup U i) y = x i
  exists_frame : ∀ s : S.space, ∃ (N : Opens S.space) (n : ℕ) (e : Fin n → sections N), s ∈ N ∧
    ∀ U (h : U ≤ N), Function.Bijective
      (Fintype.linearCombination (S.functions U) fun i => restrict h (e i))

/-- Linear maps from free families are continuous. -/
theorem continuous_of_linear {S : Supermanifold.{u}} {M : ModuleSheaf S} {U : Opens S.space}
    {ι : Type} [Fintype ι] (L : (ι → S.functions U) →ₗ[S.functions U] M.sections U) :
    Continuous fun x : (freeFamily S ι).sections U => L x := by
  classical
  let := functionsTopology S U
  refine (continuous_finsetSum Finset.univ fun i _ => (M.continuous_smul U).comp
    ((continuous_apply i).prodMk
      (continuous_const (y := L fun j => if i = j then 1 else 0)))).congr fun a => ?_
  exact (L.pi_apply_eq_sum_univ a).symm

namespace LocallyFree

variable {S : Supermanifold.{u}} (V : LocallyFree S) (s : S.space) {U W : Opens S.space}

instance : AddCommGroup (V.sections U) := V.addCommGroup U

instance : Module (S.functions U) (V.sections U) := V.module U

instance : Module ℝ (V.sections U) := V.realModule U

instance : IsScalarTower ℝ (S.functions U) (V.sections U) := V.isScalarTower U

/-- A neighbourhood of a point with a frame. -/
def nbhd : Opens S.space := (V.exists_frame s).choose

/-- The rank at a point. -/
def rank : ℕ := (V.exists_frame s).choose_spec.choose

/-- A frame near a point. -/
def frame : Fin (V.rank s) → V.sections (V.nbhd s) :=
  (V.exists_frame s).choose_spec.choose_spec.choose

theorem mem_nbhd : s ∈ V.nbhd s := (V.exists_frame s).choose_spec.choose_spec.choose_spec.1

/-- The coefficients of sections near a point. -/
def equiv (h : U ≤ V.nbhd s) :
    (Fin (V.rank s) → S.functions U) ≃ₗ[S.functions U] V.sections U :=
  .ofBijective (Fintype.linearCombination (S.functions U) fun i => V.restrict h (V.frame s i))
    ((V.exists_frame s).choose_spec.choose_spec.choose_spec.2 U h)

/-- The coefficients of a section near a point. -/
def coord (U : Opens S.space) :
    V.sections U →ₗ[ℝ] (freeFamily S (Fin (V.rank s))).sections (U ⊓ V.nbhd s) :=
  ((V.equiv s inf_le_right).symm.toLinearMap.restrictScalars ℝ).comp (V.restrict inf_le_left)

/-- The coefficients of a section. -/
def coords (U : Opens S.space) :
    V.sections U →ₗ[ℝ] ∀ s, (freeFamily S (Fin (V.rank s))).sections (U ⊓ V.nbhd s) :=
  LinearMap.pi fun s => V.coord s U

theorem linearCombination_restrict {N : Opens S.space} {ι : Type} [Fintype ι] (e : ι → V.sections N)
    (h : U ≤ W) (h' : W ≤ N) (a : ι → S.functions W) :
    Fintype.linearCombination (S.functions U) (fun i => V.restrict (h.trans h') (e i))
      (fun i => S.restrict h (a i)) = V.restrict h
        (Fintype.linearCombination (S.functions W) (fun i => V.restrict h' (e i)) a) := by
  simp only [Fintype.linearCombination_apply, map_sum, V.restrict_smul, V.restrict_restrict]

theorem equiv_restrict (h : U ≤ W) (h' : W ≤ V.nbhd s) (a : Fin (V.rank s) → S.functions W) :
    V.equiv s (h.trans h') (fun i => S.restrict h (a i)) = V.restrict h (V.equiv s h' a) :=
  V.linearCombination_restrict _ h h' a

theorem equiv_coord (x : V.sections U) :
    V.equiv s inf_le_right (V.coord s U x) = V.restrict inf_le_left x :=
  (V.equiv s inf_le_right).apply_symm_apply _

theorem coord_restrict (h : U ≤ W) (x : V.sections W) : V.coord s U (V.restrict h x) =
    (freeFamily S _).restrict (inf_le_inf_right _ h) (V.coord s W x) := by
  refine (V.equiv s inf_le_right).injective ((V.equiv_coord s _).trans ?_)
  refine Eq.trans ?_ ((congrArg (V.restrict _) (V.equiv_coord s x)).symm.trans
    (V.equiv_restrict s (inf_le_inf_right _ h) inf_le_right _).symm)
  rw [V.restrict_restrict, V.restrict_restrict]

/-- Sections on the neighbourhoods with a frame that agree on the intersections are the restrictions
of a unique section. -/
theorem existsUnique_section (x : ∀ s, V.sections (U ⊓ V.nbhd s))
    (hx : ∀ s t, V.restrict (inf_le_left : U ⊓ V.nbhd s ⊓ (U ⊓ V.nbhd t) ≤ _) (x s) =
      V.restrict inf_le_right (x t)) :
    ∃! y : V.sections U, ∀ s, V.restrict inf_le_left y = x s := by
  suffices ∀ O (hO : iSup (fun s => U ⊓ V.nbhd s) = O) (h : ∀ s, U ⊓ V.nbhd s ≤ O),
      ∃! y : V.sections O, ∀ s, V.restrict (h s) y = x s from
    this U (le_antisymm (iSup_le fun s => inf_le_left) fun s hs =>
      Opens.mem_iSup.2 ⟨s, hs, V.mem_nbhd s⟩) fun s => inf_le_left
  rintro _ rfl h
  exact V.glue _ x hx

theorem coords_injective (U : Opens S.space) : Function.Injective (V.coords U) := fun x y h => by
  refine (V.existsUnique_section (fun s => V.restrict inf_le_left x) fun s t => by
    rw [V.restrict_restrict, V.restrict_restrict]).unique (fun s => rfl) fun s => ?_
  rw [← equiv_coord, ← equiv_coord]
  exact congrArg (V.equiv s inf_le_right) (congrFun h s).symm

/-- The change of coefficients from one frame to another. -/
def transition (t : S.space) (hs : U ≤ V.nbhd s) (ht : U ≤ V.nbhd t)
    (a : (freeFamily S (Fin (V.rank s))).sections U) :
    (freeFamily S (Fin (V.rank t))).sections U :=
  (V.equiv t ht).symm (V.equiv s hs a)

theorem continuous_transition (t : S.space) (hs : U ≤ V.nbhd s) (ht : U ≤ V.nbhd t) :
    Continuous (V.transition s t hs ht) :=
  continuous_of_linear (M := freeFamily S _) ((V.equiv s hs).trans (V.equiv t ht).symm).toLinearMap

theorem isClosed_range_coords (U : Opens S.space) : IsClosed (range (V.coords U)) := by
  have h : range (V.coords U) = ⋂ (s) (t), {a | V.transition s t (inf_le_left.trans inf_le_right)
      (inf_le_right.trans inf_le_right) ((freeFamily S _).restrict
        (inf_le_left : U ⊓ V.nbhd s ⊓ (U ⊓ V.nbhd t) ≤ _) (a s)) =
      (freeFamily S _).restrict inf_le_right (a t)} := by
    ext a
    simp only [mem_iInter, mem_ofPred_eq]
    have key : ∀ s t, _ ↔ _ := fun s t => ((V.equiv t _).symm_apply_eq).trans (Eq.congr
      (V.equiv_restrict s (inf_le_left : U ⊓ V.nbhd s ⊓ (U ⊓ V.nbhd t) ≤ _) inf_le_right (a s))
      (V.equiv_restrict t inf_le_right inf_le_right (a t)))
    refine Iff.trans ⟨?_, fun h => ?_⟩ (forall₂_congr key).symm
    · rintro ⟨x, rfl⟩ s t
      refine (congrArg (V.restrict _) (V.equiv_coord s x)).trans
        (Eq.trans ?_ (congrArg (V.restrict _) (V.equiv_coord t x)).symm)
      rw [V.restrict_restrict, V.restrict_restrict]
    · obtain ⟨x, hx, -⟩ := V.existsUnique_section (fun s => V.equiv s inf_le_right (a s)) h
      exact ⟨x, funext fun s => (V.equiv s _).injective ((V.equiv_coord s x).trans (hx s))⟩
  rw [h]
  exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_eq
    ((V.continuous_transition s t _ _).comp
      (((freeFamily S _).continuous_restrict _).comp (continuous_apply s)))
    (((freeFamily S _).continuous_restrict _).comp (continuous_apply t))

instance : UniformSpace (V.sections U) :=
  .comap (V.coords U) inferInstance

theorem continuous_coord (U : Opens S.space) : Continuous (V.coord s U) :=
  continuous_pi_iff.1 (continuous_induced_dom (f := V.coords U)) s

variable {V} in
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → V.sections U} :
    Continuous f ↔ ∀ s, Continuous fun x => V.coord s U (f x) :=
  continuous_induced_rng.trans continuous_pi_iff

theorem coord_smul (a : S.functions U) (x : V.sections U) :
    V.coord s U (a • x) =
      S.restrict (inf_le_left : U ⊓ V.nbhd s ≤ U) a • V.coord s U x := by
  refine (V.equiv s inf_le_right).injective ((V.equiv_coord s _).trans ?_)
  rw [V.restrict_smul, ← equiv_coord]
  exact ((V.equiv s inf_le_right).map_smul _ _).symm

theorem continuous_restrict (h : U ≤ W) : Continuous (V.restrict h) :=
  continuous_iff.2 fun s => (((freeFamily S _).continuous_restrict (inf_le_inf_right _ h)).comp
    (V.continuous_coord s W)).congr fun x => (V.coord_restrict s h x).symm

theorem parity_equiv (h : U ≤ V.nbhd s) (a : Fin (V.rank s) → S.functions U) :
    V.parity U (V.equiv s h a) = Fintype.linearCombination (S.functions U)
      (fun i => V.restrict h (V.parity _ (V.frame s i))) fun i => (S.functions U).parity (a i) := by
  refine (congrArg (V.parity U) (Fintype.linearCombination_apply _ _ _)).trans ?_
  simp only [map_sum, V.parity_smul, V.restrict_parity, Fintype.linearCombination_apply]

theorem continuous_parity (U : Opens S.space) : Continuous (V.parity U) := by
  refine continuous_iff.2 fun s => Continuous.congr ((continuous_of_linear (M := freeFamily S _)
    ((V.equiv s inf_le_right).symm.toLinearMap.comp (Fintype.linearCombination
      (S.functions (U ⊓ V.nbhd s)) fun i => V.restrict inf_le_right
        (V.parity _ (V.frame s i))))).comp (((freeFamily S _).continuous_parity _).comp
          (V.continuous_coord s U))) fun x => ?_
  exact (V.equiv s inf_le_right).injective <| ((V.equiv s _).apply_symm_apply _).trans <|
    (V.parity_equiv s _ _).symm.trans <| (congrArg (V.parity _) (V.equiv_coord s x)).trans <|
      (V.restrict_parity _ x).symm.trans (V.equiv_coord s _).symm

/-- The family of topological vector spaces given by a locally free sheaf. -/
def toModuleSheaf : ModuleSheaf S where
  sections := V.sections
  isUniformAddGroup U := .comap (V.coords U)
  completeSpace U := IsUniformInducing.completeSpace ⟨rfl⟩ (V.isClosed_range_coords U).isComplete
  t2Space U := .of_injective_continuous (V.coords_injective U) continuous_induced_dom
  locallyConvexSpace U := .induced (V.coords U)
  continuousRealSMul U := continuousSMul_induced (V.coords U)
  continuous_smul U := by
    let (W : Opens S.space) := functionsTopology S W
    refine continuous_iff.2 fun s => ?_
    simp only [coord_smul]
    exact ((freeFamily S _).continuous_smul _).comp ((((functionsSheaf S).continuous_restrict
      inf_le_left).comp continuous_fst).prodMk ((V.continuous_coord s U).comp continuous_snd))
  parity := V.parity
  parity_parity := V.parity_parity
  parity_smul := V.parity_smul
  continuous_parity := V.continuous_parity
  restrict := V.restrict
  restrict_refl := V.restrict_refl
  restrict_restrict := V.restrict_restrict
  restrict_smul := V.restrict_smul
  restrict_parity := V.restrict_parity
  continuous_restrict := V.continuous_restrict
  glue := V.glue
  isInducing_restrict {ι} U := by
    let r : V.sections (iSup U) → ∀ i, V.sections (U i) := fun y i => V.restrict (le_iSup U i) y
    have hr : Continuous r := continuous_pi fun i => V.continuous_restrict _
    refine ⟨le_antisymm hr.le_induced (continuous_id_iff_le.1 ?_)⟩
    let := TopologicalSpace.induced r inferInstance
    refine continuous_iff.2 fun s => (freeFamily S _).continuous_of_near fun t ht => ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 ht.1
    exact ⟨U i ⊓ V.nbhd s, inf_le_inf_right _ (le_iSup U i), ⟨hi, ht.2⟩, ((V.continuous_coord s
      (U i)).comp (continuous_pi_iff.1 (continuous_induced_dom (f := r)) i)).congr
        fun y => V.coord_restrict s _ y⟩

/-- The topology is that of the coefficients in any basis. -/
theorem isBasis {N : Opens S.space} {ι : Type} [Fintype ι] {e : ι → V.sections N}
    (he : ∀ U (h : U ≤ N), Function.Bijective
      (Fintype.linearCombination (S.functions U) fun i => V.restrict h (e i))) :
    V.toModuleSheaf.IsBasis e := by
  intro U h
  let := functionsTopology S U
  let c : ∀ {W : Opens S.space}, W ≤ N → ((ι → S.functions W) ≃ₗ[S.functions W] V.sections W) :=
    fun hW => .ofBijective _ (he _ hW)
  refine (Homeomorph.mk (c h).toEquiv ?_ ?_).isHomeomorph
  · exact continuous_of_linear (M := V.toModuleSheaf) (c h).toLinearMap
  · refine (freeFamily S ι).continuous_of_near fun s hs => ?_
    let d := (V.equiv s inf_le_right).trans (c (inf_le_left.trans h)).symm
    have hd := continuous_of_linear (M := freeFamily S ι) d.toLinearMap
    refine ⟨U ⊓ V.nbhd s, inf_le_left, ⟨hs, V.mem_nbhd s⟩,
      (hd.comp (V.continuous_coord s U)).congr fun x => (c (inf_le_left.trans h)).injective ?_⟩
    exact ((c _).apply_symm_apply _).trans ((V.equiv_coord s x).trans
      ((congrArg (V.restrict _) ((c h).apply_symm_apply x)).symm.trans
        (V.linearCombination_restrict e inf_le_left h _).symm))

end LocallyFree

end Supermanifold

end
