import Canon.Lemmas.StableHomotopy.CharacterLift
import Canon.Lemmas.StableHomotopy.Preadditive
import Canon.Lemmas.StableHomotopy.SphereShiftClasses

/-!
# Presentations of classes of maps as a cokernel of characters, and suspensions

Let `F` be a spectrum with a homomorphism `κ : π_k F → M` to an abelian group and let
`x : M' → N` be a homomorphism of abelian groups.  The spectrum `F` presents its classes with
trivial homomorphism as the cokernel of `x_*` (`SequentialSpectrum.PresentsKernel`) when there
are homomorphisms `Φ_B : Hom (π_j B, N) → [B, F]`, natural in the spectrum `B`, whose kernel is
the image of `x_* : Hom (π_j B, M') → Hom (π_j B, N)` and whose image is the group of the
classes `g : B ⟶ F` of the homotopy category with `κ ∘ π_k g` trivial: that group of classes is
the cokernel of `x_*`, naturally in `B`.

This property is carried along isomorphisms of the homotopy category, and it passes to the
suspension of `F`, with `π_{k+1}` and `π_{j+1}`, and back from the suspension: the suspension
functor is an isomorphism `[B, F] ≃ [B ∧ S¹, F ∧ S¹]`, natural in `B`, and so is
`[B, F ∧ S¹] ≃ [ΩB, F]`.  A property that passes to, or from, the suspension along the
suspension isomorphism passes to, or from, the `n`-fold suspension.

## Main results

* `SequentialSpectrum.PresentsKernel.of_addEquiv`: transport of a presentation along natural
  isomorphisms of the groups of classes and of the homotopy groups.
* `SequentialSpectrum.PresentsKernel.suspension`, `SequentialSpectrum.PresentsKernel.of_suspension`,
  `SequentialSpectrum.PresentsKernel.of_iso`: suspension, desuspension, isomorphisms.
* `SequentialSpectrum.exists_mulEquiv_iterate_suspension`,
  `SequentialSpectrum.exists_mulEquiv_of_iterate_suspension`: iteration.
-/

universe u

open CategoryTheory

noncomputable section

namespace SequentialSpectrum

variable {M M' N : Type*} [CommGroup M] [CommGroup M'] [CommGroup N]

/-- A spectrum `F` with a homomorphism `κ : π_k F → M` presents its classes with trivial
homomorphism as the cokernel of `x_*`, for a homomorphism `x : M' → N`, when there are
homomorphisms `Φ_B : Hom (π_j B, N) → [B, F]`, natural in the spectrum `B` for the morphisms of
the homotopy category, such that the kernel of `Φ_B` is the image of
`x_* : Hom (π_j B, M') → Hom (π_j B, N)` and the image of `Φ_B` is the group of the classes `g`
with `κ ∘ π_k g` trivial. -/
def PresentsKernel (x : M' →* N) (j k : ℤ) (F : SequentialSpectrum.{u})
    (κ : F.homotopyGroup k →* M) : Prop :=
  ∃ Φ : ∀ B : SequentialSpectrum.{u},
      (B.homotopyGroup j →* N) →* Multiplicative (HomotopyClasses B F),
    (∀ B c, Φ B c = 1 ↔ ∃ a : B.homotopyGroup j →* M', x.comp a = c) ∧
    (∀ B (g : HomotopyClasses B F), κ.comp ((hoHomotopyGroupCommGrp k).map g).hom = 1 ↔
      ∃ c, Φ B c = Multiplicative.ofAdd g) ∧
    ∀ (B B' : SequentialSpectrum.{u}) (b : HomotopyClasses B' B) (c : B.homotopyGroup j →* N),
      Φ B' (c.comp ((hoHomotopyGroupCommGrp j).map b).hom) =
        Multiplicative.ofAdd (b ≫ Multiplicative.toAdd (Φ B c))

/-- Transport of a presentation.  Let `B ↦ S B` be an operation on spectra, with an operation on
the morphisms of the homotopy category, and let `T_B : [B, F] ≃ [S B, F']` and
`ν_B : π_j B ≃ π_{j'} (S B)` be isomorphisms of groups that are natural in `B`, such that
`κ ∘ π_k g` is trivial exactly when `κ' ∘ π_{k'} (T_B g)` is.  If `F'` presents its classes with
trivial homomorphism `κ'` as the cokernel of `x_*` on the characters of `π_{j'}`, then `F`
presents its classes with trivial homomorphism `κ` as the cokernel of `x_*` on the characters
of `π_j`. -/
theorem PresentsKernel.of_addEquiv (x : M' →* N) {F F' : SequentialSpectrum.{u}} {j j' k k' : ℤ}
    {κ : F.homotopyGroup k →* M} {κ' : F'.homotopyGroup k' →* M}
    (S : SequentialSpectrum.{u} → SequentialSpectrum.{u})
    (Smap : ∀ {B' B : SequentialSpectrum.{u}}, HomotopyClasses B' B →
      HomotopyClasses (S B') (S B))
    (T : ∀ B : SequentialSpectrum.{u}, HomotopyClasses B F ≃+ HomotopyClasses (S B) F')
    (ν : ∀ B : SequentialSpectrum.{u}, B.homotopyGroup j ≃* (S B).homotopyGroup j')
    (hT : ∀ {B' B : SequentialSpectrum.{u}} (b : HomotopyClasses B' B)
      (g : HomotopyClasses B F), T B' (b ≫ g) = Smap b ≫ T B g)
    (hν : ∀ {B' B : SequentialSpectrum.{u}} (b : HomotopyClasses B' B)
      (y : B'.homotopyGroup j), ν B (((hoHomotopyGroupCommGrp j).map b).hom y) =
        ((hoHomotopyGroupCommGrp j').map (Smap b)).hom (ν B' y))
    (hz : ∀ (B : SequentialSpectrum.{u}) (g : HomotopyClasses B F),
      κ.comp ((hoHomotopyGroupCommGrp k).map g).hom = 1 ↔
        κ'.comp ((hoHomotopyGroupCommGrp k').map (T B g)).hom = 1)
    (h : PresentsKernel x j' k' F' κ') : PresentsKernel x j k F κ := by
  obtain ⟨Φ', h₁, h₂, h₃⟩ := h
  let Φ : ∀ B : SequentialSpectrum.{u},
      (B.homotopyGroup j →* N) →* Multiplicative (HomotopyClasses B F) := fun B =>
    (AddEquiv.toMultiplicative (T B).symm).toMonoidHom.comp
      ((Φ' (S B)).comp (MonoidHom.compHom' (ν B).symm.toMonoidHom))
  have hΦ (B : SequentialSpectrum.{u}) (c : B.homotopyGroup j →* N) : Φ B c =
      Multiplicative.ofAdd ((T B).symm (Multiplicative.toAdd
        (Φ' (S B) (c.comp (ν B).symm.toMonoidHom)))) := rfl
  have hν₁ (B : SequentialSpectrum.{u}) (c : B.homotopyGroup j →* N) :
      (c.comp (ν B).symm.toMonoidHom).comp (ν B).toMonoidHom = c :=
    MonoidHom.ext fun b => congrArg c ((ν B).symm_apply_apply b)
  have hν₂ (B : SequentialSpectrum.{u}) (c : (S B).homotopyGroup j' →* N) :
      (c.comp (ν B).toMonoidHom).comp (ν B).symm.toMonoidHom = c :=
    MonoidHom.ext fun b => congrArg c ((ν B).apply_symm_apply b)
  refine ⟨Φ, fun B c => ?_, fun B g => ?_, fun B B' b c => ?_⟩
  · have h3 : Φ B c = 1 ↔ Φ' (S B) (c.comp (ν B).symm.toMonoidHom) = 1 := by
      rw [hΦ]
      constructor
      · intro h
        have h4 : (T B).symm (Multiplicative.toAdd
            (Φ' (S B) (c.comp (ν B).symm.toMonoidHom))) = 0 :=
          Multiplicative.ofAdd.injective h
        exact Multiplicative.toAdd.injective
          ((map_eq_zero_iff (T B).symm (T B).symm.injective).1 h4)
      · intro h
        rw [h]
        exact congrArg Multiplicative.ofAdd (map_zero (T B).symm)
    rw [h3, h₁]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a.comp (ν B).toMonoidHom, ?_⟩
      rw [← hν₁ B c, ← ha]
      rfl
    · rintro ⟨a, rfl⟩
      exact ⟨a.comp (ν B).symm.toMonoidHom, rfl⟩
  · rw [hz, h₂]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c.comp (ν B).toMonoidHom, ?_⟩
      rw [hΦ, hν₂, hc]
      exact congrArg Multiplicative.ofAdd ((T B).symm_apply_apply g)
    · rintro ⟨c, hc⟩
      refine ⟨c.comp (ν B).symm.toMonoidHom, ?_⟩
      rw [hΦ] at hc
      have h5 : (T B).symm (Multiplicative.toAdd
          (Φ' (S B) (c.comp (ν B).symm.toMonoidHom))) = g :=
        Multiplicative.ofAdd.injective hc
      rw [← h5, (T B).apply_symm_apply]
      rfl
  · -- naturality
    have h6 : (c.comp ((hoHomotopyGroupCommGrp j).map b).hom).comp (ν B').symm.toMonoidHom =
        (c.comp (ν B).symm.toMonoidHom).comp ((hoHomotopyGroupCommGrp j').map (Smap b)).hom := by
      refine MonoidHom.ext fun y => congrArg c ?_
      have h7 := hν b ((ν B').symm y)
      rw [(ν B').apply_symm_apply] at h7
      exact ((ν B).symm_apply_eq.2 h7.symm).symm
    have e1 : Φ' (S B') ((c.comp ((hoHomotopyGroupCommGrp j).map b).hom).comp
        (ν B').symm.toMonoidHom) = Multiplicative.ofAdd (Smap b ≫ Multiplicative.toAdd
          (Φ' (S B) (c.comp (ν B).symm.toMonoidHom))) :=
      (congrArg (Φ' (S B')) h6).trans (h₃ (S B) (S B') (Smap b) _)
    refine (hΦ B' _).trans (congrArg Multiplicative.ofAdd ?_)
    refine (congrArg (fun w => (T B').symm (Multiplicative.toAdd w)) e1).trans ?_
    refine (T B').symm_apply_eq.2 (Eq.symm ?_)
    exact (hT b _).trans (congrArg (Smap b ≫ ·) ((T B).apply_symm_apply _))

section Suspension

variable (B F : SequentialSpectrum.{u})

/-- The suspension functor of the homotopy category of spectra, as an isomorphism
`[B, F] ≃ [B ∧ S¹, F ∧ S¹]` of groups of classes of maps. -/
def suspensionAddEquiv : HomotopyClasses B F ≃+ HomotopyClasses B.suspension F.suspension :=
  have : hoSuspension.{u}.Additive := Functor.additive_of_preserves_binary_products _
  AddEquiv.ofBijective (hoSuspension.mapAddHom (X := toHomotopyCategory.obj B)
    (Y := toHomotopyCategory.obj F)) ⟨hoSuspension.map_injective, hoSuspension.map_surjective⟩

variable {B F}

/-- The isomorphism `[B, F] ≃ [B ∧ S¹, F ∧ S¹]` sends a class to its suspension. -/
theorem suspensionAddEquiv_apply (g : HomotopyClasses B F) :
    suspensionAddEquiv B F g = hoSuspension.map g := rfl

variable (B)

/-- The isomorphism `ΩB ∧ S¹ ≅ B` of the homotopy category of spectra, the class of the
evaluation map. -/
def loopCounitIso : toHomotopyCategory.obj B.loop.suspension ≅ toHomotopyCategory.obj B :=
  have : IsIso (toHomotopyCategory.map B.loopCounit) :=
    weakEquivalences.Q_inverts _ B.weakEquivalences_loopCounit
  asIso (toHomotopyCategory.map B.loopCounit)

variable {B}

/-- The isomorphisms `ΩB ∧ S¹ ≅ B` are natural for the morphisms of the homotopy category. -/
theorem loopCounitIso_hom_naturality {B' : SequentialSpectrum.{u}} (b : HomotopyClasses B' B) :
    hoSuspension.map (hoLoop.map b) ≫ (loopCounitIso B).hom = (loopCounitIso B').hom ≫ b := by
  have h := hoSuspensionLoopAdjunction.counit.naturality b
  rw [hoSuspensionLoopAdjunction_counit_app, hoSuspensionLoopAdjunction_counit_app] at h
  exact h

/-- The inverses of the isomorphisms `ΩB ∧ S¹ ≅ B` are natural for the morphisms of the homotopy
category. -/
theorem loopCounitIso_inv_naturality {B' : SequentialSpectrum.{u}} (b : HomotopyClasses B' B) :
    (loopCounitIso B').inv ≫ hoSuspension.map (hoLoop.map b) = b ≫ (loopCounitIso B).inv := by
  have h1 : hoSuspension.map (hoLoop.map b) =
      ((loopCounitIso B').hom ≫ b) ≫ (loopCounitIso B).inv :=
    (Iso.eq_comp_inv (loopCounitIso B)).2 (loopCounitIso_hom_naturality b)
  exact (Iso.inv_comp_eq (loopCounitIso B')).2 (h1.trans (Category.assoc _ _ _))

variable (B F)

/-- The isomorphism `[B, F ∧ S¹] ≃ [ΩB, F]` of groups of classes of maps: a class is composed
with the isomorphism `ΩB ∧ S¹ ≅ B` and desuspended. -/
def loopAddEquiv : HomotopyClasses B F.suspension ≃+ HomotopyClasses B.loop F :=
  AddEquiv.trans
    { toFun := fun g => (loopCounitIso B).hom ≫ g
      invFun := fun g => (loopCounitIso B).inv ≫ g
      left_inv := fun g => Iso.inv_hom_id_assoc _ g
      right_inv := fun g => Iso.hom_inv_id_assoc _ g
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }
    (suspensionAddEquiv B.loop F).symm

variable {B F}

/-- The suspension of the image of a class under `[B, F ∧ S¹] ≃ [ΩB, F]` is the class composed
with the isomorphism `ΩB ∧ S¹ ≅ B`. -/
theorem map_loopAddEquiv (g : HomotopyClasses B F.suspension) :
    hoSuspension.map (loopAddEquiv B F g) = (loopCounitIso B).hom ≫ g :=
  (suspensionAddEquiv B.loop F).apply_symm_apply _

/-- The isomorphisms `[B, F ∧ S¹] ≃ [ΩB, F]` are natural in `B`. -/
theorem loopAddEquiv_comp {B' : SequentialSpectrum.{u}} (b : HomotopyClasses B' B)
    (g : HomotopyClasses B F.suspension) :
    loopAddEquiv B' F (b ≫ g) = hoLoop.map b ≫ loopAddEquiv B F g := by
  refine hoSuspension.map_injective ((map_loopAddEquiv (b ≫ g)).trans (Eq.symm ?_))
  refine (hoSuspension.map_comp (hoLoop.map b) (loopAddEquiv B F g)).trans ?_
  refine (congrArg (hoSuspension.map (hoLoop.map b) ≫ ·) (map_loopAddEquiv g)).trans ?_
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ g) (loopCounitIso_hom_naturality b))).trans (Category.assoc _ _ _)

variable (B)

/-- The isomorphism `π_{k+1} B ≃ π_k (ΩB)` induced by the isomorphism `ΩB ∧ S¹ ≅ B` of the
homotopy category and the suspension isomorphism. -/
def loopMulEquiv (k : ℤ) : B.homotopyGroup (k + 1) ≃* B.loop.homotopyGroup k :=
  (homotopyGroupMulEquivOfIso (loopCounitIso B).symm (k + 1)).trans
    (B.loop.suspensionHomotopyGroupEquiv k).symm

variable {B}

/-- The suspension isomorphism `π_k (ΩB) ≃ π_{k+1} (ΩB ∧ S¹)` after the isomorphism
`π_{k+1} B ≃ π_k (ΩB)` is the map induced on `π_{k+1}` by the inverse of `ΩB ∧ S¹ ≅ B`. -/
theorem suspensionHomotopyGroupEquiv_loopMulEquiv (k : ℤ) (z : B.homotopyGroup (k + 1)) :
    B.loop.suspensionHomotopyGroupEquiv k (loopMulEquiv B k z) =
      ((hoHomotopyGroupCommGrp (k + 1)).map (loopCounitIso B).inv).hom z :=
  (B.loop.suspensionHomotopyGroupEquiv k).apply_symm_apply _

/-- The isomorphisms `π_{k+1} B ≃ π_k (ΩB)` are natural for the morphisms of the homotopy
category. -/
theorem loopMulEquiv_map (k : ℤ) {B' : SequentialSpectrum.{u}} (b : HomotopyClasses B' B)
    (y : B'.homotopyGroup (k + 1)) :
    loopMulEquiv B k (((hoHomotopyGroupCommGrp (k + 1)).map b).hom y) =
      ((hoHomotopyGroupCommGrp k).map (hoLoop.map b)).hom (loopMulEquiv B' k y) := by
  refine (B.loop.suspensionHomotopyGroupEquiv k).injective ?_
  refine (suspensionHomotopyGroupEquiv_loopMulEquiv k _).trans (Eq.symm ?_)
  refine (hoHomotopyGroupCommGrp_map_hoSuspension k (hoLoop.map b)
    (loopMulEquiv B' k y)).symm.trans ?_
  refine (congrArg ((hoHomotopyGroupCommGrp (k + 1)).map (hoSuspension.map (hoLoop.map b))).hom
    (suspensionHomotopyGroupEquiv_loopMulEquiv k y)).trans ?_
  refine (map_comp_hom_apply (F := hoHomotopyGroupCommGrp (k + 1)) (loopCounitIso B').inv
    (hoSuspension.map (hoLoop.map b)) y).symm.trans ?_
  refine (congrArg (fun φ : toHomotopyCategory.obj B' ⟶
      toHomotopyCategory.obj B.loop.suspension =>
        ((hoHomotopyGroupCommGrp (k + 1)).map φ).hom y) (loopCounitIso_inv_naturality b)).trans ?_
  exact map_comp_hom_apply (F := hoHomotopyGroupCommGrp (k + 1)) b (loopCounitIso B).inv y

/-- The homomorphism `π_{k+1} B → π_{k+1} (F ∧ S¹)` of a class of maps corresponds to the
homomorphism `π_k (ΩB) → π_k F` of its image in `[ΩB, F]`, under the suspension
isomorphisms. -/
theorem map_loopAddEquiv_loopMulEquiv (k : ℤ) (g : HomotopyClasses B F.suspension)
    (z : B.homotopyGroup (k + 1)) :
    ((hoHomotopyGroupCommGrp k).map (loopAddEquiv B F g)).hom (loopMulEquiv B k z) =
      (F.suspensionHomotopyGroupEquiv k).symm
        (((hoHomotopyGroupCommGrp (k + 1)).map g).hom z) := by
  refine ((F.suspensionHomotopyGroupEquiv k).symm_apply_eq.2 (Eq.symm ?_)).symm
  refine (hoHomotopyGroupCommGrp_map_hoSuspension k (loopAddEquiv B F g)
    (loopMulEquiv B k z)).symm.trans ?_
  refine (congrArg ((hoHomotopyGroupCommGrp (k + 1)).map
    (hoSuspension.map (loopAddEquiv B F g))).hom
      (suspensionHomotopyGroupEquiv_loopMulEquiv k z)).trans ?_
  refine (map_comp_hom_apply (F := hoHomotopyGroupCommGrp (k + 1)) (loopCounitIso B).inv
    (hoSuspension.map (loopAddEquiv B F g)) z).symm.trans ?_
  refine congrArg (fun φ : toHomotopyCategory.obj B ⟶ toHomotopyCategory.obj F.suspension =>
    ((hoHomotopyGroupCommGrp (k + 1)).map φ).hom z) ?_
  exact (congrArg ((loopCounitIso B).inv ≫ ·) (map_loopAddEquiv g)).trans
    (Iso.inv_hom_id_assoc (loopCounitIso B) g)

end Suspension

/-- The suspension isomorphisms `π_j B ≃ π_k (B ∧ S¹)`, for `j + 1 = k`, are natural for the
morphisms of the homotopy category of spectra. -/
theorem exists_mulEquiv_suspension (j k : ℤ) (h : j + 1 = k) :
    ∃ τ : ∀ B : SequentialSpectrum.{u}, B.homotopyGroup j ≃* B.suspension.homotopyGroup k,
      ∀ {B' B : SequentialSpectrum.{u}} (b : HomotopyClasses B' B) (y : B'.homotopyGroup j),
        τ B (((hoHomotopyGroupCommGrp j).map b).hom y) =
          ((hoHomotopyGroupCommGrp k).map (hoSuspension.map b)).hom (τ B' y) := by
  subst h
  exact ⟨fun B => B.suspensionHomotopyGroupEquiv j,
    fun b y => (hoHomotopyGroupCommGrp_map_hoSuspension j b y).symm⟩

section Steps

variable (x : M' →* N) {F : SequentialSpectrum.{u}} {j k : ℤ}

/-- A presentation of the classes with trivial homomorphism passes to the suspension, with
`π_{k+1}`, `π_{j+1}` and the homomorphism `κ ∘ σ⁻¹`, where `σ : π_k F ≃ π_{k+1} (F ∧ S¹)` is the
suspension isomorphism. -/
theorem PresentsKernel.suspension {κ : F.homotopyGroup k →* M} (h : PresentsKernel x j k F κ) :
    PresentsKernel x (j + 1) (k + 1) F.suspension
      (κ.comp (F.suspensionHomotopyGroupEquiv k).symm.toMonoidHom) := by
  refine PresentsKernel.of_addEquiv x (fun B => B.loop) (fun b => hoLoop.map b)
    (fun B => loopAddEquiv B F) (fun B => loopMulEquiv B j) (fun b g => loopAddEquiv_comp b g)
    (fun b y => loopMulEquiv_map j b y) (fun B g => ?_) h
  constructor
  · intro hg
    refine MonoidHom.ext fun y => ?_
    have h1 := congrArg (fun ψ : B.homotopyGroup (k + 1) →* M =>
      ψ ((loopMulEquiv B k).symm y)) hg
    refine Eq.trans (congrArg κ ?_) h1
    refine Eq.trans ?_ (map_loopAddEquiv_loopMulEquiv k g ((loopMulEquiv B k).symm y))
    exact congrArg _ ((loopMulEquiv B k).apply_symm_apply y).symm
  · intro hg
    refine MonoidHom.ext fun z => ?_
    have h1 := congrArg (fun ψ : B.loop.homotopyGroup k →* M => ψ (loopMulEquiv B k z)) hg
    exact (congrArg κ (map_loopAddEquiv_loopMulEquiv k g z).symm).trans h1

/-- A presentation of the classes with trivial homomorphism passes from the suspension, with
`π_k`, `π_j` and the homomorphism `κ ∘ σ`, where `σ : π_k F ≃ π_{k+1} (F ∧ S¹)` is the
suspension isomorphism. -/
theorem PresentsKernel.of_suspension {κ : F.suspension.homotopyGroup (k + 1) →* M}
    (h : PresentsKernel x (j + 1) (k + 1) F.suspension κ) :
    PresentsKernel x j k F (κ.comp (F.suspensionHomotopyGroupEquiv k).toMonoidHom) := by
  refine PresentsKernel.of_addEquiv x (fun B => B.suspension) (fun b => hoSuspension.map b)
    (fun B => suspensionAddEquiv B F) (fun B => B.suspensionHomotopyGroupEquiv j)
    (fun b g => hoSuspension.map_comp b g)
    (fun b y => (hoHomotopyGroupCommGrp_map_hoSuspension j b y).symm) (fun B g => ?_) h
  rw [suspensionAddEquiv_apply]
  constructor
  · intro hg
    refine MonoidHom.ext fun y => ?_
    have h1 := congrArg (fun ψ : B.homotopyGroup k →* M =>
      ψ ((B.suspensionHomotopyGroupEquiv k).symm y)) hg
    refine Eq.trans (congrArg κ ?_) h1
    refine Eq.trans ?_ (hoHomotopyGroupCommGrp_map_hoSuspension k g _)
    exact congrArg _ ((B.suspensionHomotopyGroupEquiv k).apply_symm_apply y).symm
  · intro hg
    refine MonoidHom.ext fun b => ?_
    have h1 := congrArg (fun ψ : B.suspension.homotopyGroup (k + 1) →* M =>
      ψ (B.suspensionHomotopyGroupEquiv k b)) hg
    exact (congrArg κ (hoHomotopyGroupCommGrp_map_hoSuspension k g b).symm).trans h1

/-- A presentation of the classes with trivial homomorphism is carried along an isomorphism
`F' ≅ F` of the homotopy category. -/
theorem PresentsKernel.of_iso {F' : SequentialSpectrum.{u}}
    (i : toHomotopyCategory.obj F' ≅ toHomotopyCategory.obj F) {κ : F.homotopyGroup k →* M}
    (h : PresentsKernel x j k F κ) :
    PresentsKernel x j k F' (κ.comp (homotopyGroupMulEquivOfIso i k).toMonoidHom) := by
  let T : ∀ B : SequentialSpectrum.{u}, HomotopyClasses B F' ≃+ HomotopyClasses B F := fun B =>
    { toFun := fun g => g ≫ i.hom
      invFun := fun g => g ≫ i.inv
      left_inv := fun g => by simp
      right_inv := fun g => by simp
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _ }
  refine PresentsKernel.of_addEquiv x (fun B => B) (fun b => b) T (fun B => MulEquiv.refl _)
    (fun b g => Category.assoc b g i.hom) (fun b y => rfl) (fun B g => ?_) h
  have h1 : (κ.comp (homotopyGroupMulEquivOfIso i k).toMonoidHom).comp
      ((hoHomotopyGroupCommGrp k).map g).hom =
        κ.comp ((hoHomotopyGroupCommGrp k).map (T B g)).hom := by
    show _ = κ.comp ((hoHomotopyGroupCommGrp k).map (g ≫ i.hom)).hom
    rw [CategoryTheory.Functor.map_comp]
    rfl
  rw [h1]

end Steps

/-- A property of a spectrum with a homomorphism from a homotopy group, indexed by two degrees,
that passes to the suspension along the suspension isomorphism passes to the `n`-fold
suspension along an isomorphism `π_{k+n} (Σ^n F) ≃ π_k F`. -/
theorem exists_mulEquiv_iterate_suspension
    (P : ∀ (_ k : ℤ) (F : SequentialSpectrum.{u}), (F.homotopyGroup k →* M) → Prop)
    (hP : ∀ (j k : ℤ) (F : SequentialSpectrum.{u}) (κ : F.homotopyGroup k →* M), P j k F κ →
      P (j + 1) (k + 1) F.suspension
        (κ.comp (F.suspensionHomotopyGroupEquiv k).symm.toMonoidHom)) (n : ℕ) :
    ∀ (F : SequentialSpectrum.{u}) (j k : ℤ) (κ : F.homotopyGroup k →* M), P j k F κ →
      ∀ i m : ℤ, i = j + n → m = k + n →
        ∃ e : (suspension^[n] F).homotopyGroup m ≃* F.homotopyGroup k,
          P i m (suspension^[n] F) (κ.comp e.toMonoidHom) := by
  induction n with
  | zero =>
    intro F j k κ h i m hi hm
    obtain rfl : i = j := by rw [hi, Nat.cast_zero, add_zero]
    obtain rfl : m = k := by rw [hm, Nat.cast_zero, add_zero]
    exact ⟨MulEquiv.refl _, h⟩
  | succ n ih =>
    intro F j k κ h i m hi hm
    obtain ⟨e, he⟩ := ih F.suspension (j + 1) (k + 1) _ (hP j k F κ h) i m
      (by rw [hi, Nat.cast_succ]; ring) (by rw [hm, Nat.cast_succ]; ring)
    exact ⟨e.trans (F.suspensionHomotopyGroupEquiv k).symm, he⟩

/-- A property of a spectrum with a homomorphism from a homotopy group, indexed by two degrees,
that passes from the suspension along the suspension isomorphism passes from the `n`-fold
suspension along an isomorphism `π_k F ≃ π_{k+n} (Σ^n F)`. -/
theorem exists_mulEquiv_of_iterate_suspension
    (P : ∀ (_ k : ℤ) (F : SequentialSpectrum.{u}), (F.homotopyGroup k →* M) → Prop)
    (hP : ∀ (j k : ℤ) (F : SequentialSpectrum.{u})
      (κ : F.suspension.homotopyGroup (k + 1) →* M), P (j + 1) (k + 1) F.suspension κ →
        P j k F (κ.comp (F.suspensionHomotopyGroupEquiv k).toMonoidHom)) (n : ℕ) :
    ∀ (F : SequentialSpectrum.{u}) (j k i m : ℤ), i = j + n → m = k + n →
      ∀ κ : (suspension^[n] F).homotopyGroup m →* M, P i m (suspension^[n] F) κ →
        ∃ e : F.homotopyGroup k ≃* (suspension^[n] F).homotopyGroup m,
          P j k F (κ.comp e.toMonoidHom) := by
  induction n with
  | zero =>
    intro F j k i m hi hm κ h
    obtain rfl : i = j := by rw [hi, Nat.cast_zero, add_zero]
    obtain rfl : m = k := by rw [hm, Nat.cast_zero, add_zero]
    exact ⟨MulEquiv.refl _, h⟩
  | succ n ih =>
    intro F j k i m hi hm κ h
    obtain ⟨e, he⟩ := ih F.suspension (j + 1) (k + 1) i m
      (by rw [hi, Nat.cast_succ]; ring) (by rw [hm, Nat.cast_succ]; ring) κ h
    exact ⟨(F.suspensionHomotopyGroupEquiv k).trans e, hP j k F _ he⟩

end SequentialSpectrum
