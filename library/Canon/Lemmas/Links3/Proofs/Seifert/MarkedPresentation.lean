import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Links3.Proofs.Seifert.SeifertGroup
import Canon.Lemmas.Links3.Seifert.ReflectedTube
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedPresentation

/-!
# Marked presentations of Seifert groups: two versions that agree

The proofs mark a presentation of the group of a Seifert fibred manifold at a regular tube that is
positive for the reversed orientation, with a base point off its core and a tether to the boundary
torus.  The official version has a tube that is positive for the given orientation and its base
point on the boundary torus.  Reflecting the disc of the tube and moving the generators along the
tether gives official marked generators, and all of them.

## Main definitions

* `marks`: the reflected tube of a marked presentation and its generators, moved along the tether.

## Main results

* `isMarkedPresentation_iff`: these are the official marked generators.
-/

open Manifold3 NormalSurfaces
open scoped Manifold unitInterval

noncomputable section

namespace Published3.Links.MarkedPresentation

open FundamentalGroup ReflectedTube Seifert SeifertPresentation

/-- The class of a loop with a tether, moved along the tether, is the class of the loop. -/
theorem move_tethered {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) (γ : Path y y) :
    fundamentalGroupMulEquivOfPath p
        (fromPath (Path.Homotopic.Quotient.mk ((p.trans γ).trans p.symm))) =
      fromPath (Path.Homotopic.Quotient.mk γ) := by
  have h : fromPath (Path.Homotopic.Quotient.mk ((p.trans γ).trans p.symm)) =
      fundamentalGroupMulEquivOfPath p.symm (fromPath (Path.Homotopic.Quotient.mk γ)) := by
    rw [fundamentalGroupMulEquivOfPath_mk, Path.symm_symm]
    exact congrArg fromPath (Quotient.sound ⟨Path.Homotopy.transAssoc p γ p.symm⟩)
  have h1 := fundamentalGroupMulEquivOfPath_symm_apply p.symm
    (fromPath (Path.Homotopic.Quotient.mk γ))
  rw [Path.symm_symm] at h1
  rw [h, h1]

/-- The class of a loop with a constant tether is the class of the loop. -/
theorem refl_tethered {X : Type*} [TopologicalSpace X] {y : X} (γ : Path y y) :
    fromPath (Path.Homotopic.Quotient.mk (((Path.refl y).trans γ).trans (Path.refl y).symm)) =
      fromPath (Path.Homotopic.Quotient.mk γ) :=
  (fundamentalGroupMulEquivOfPath_refl _).symm.trans (move_tethered (Path.refl y) γ)

universe u

variable {M : Type u} [TopologicalSpace M] {S : SeifertFibration M} {ε : Bool} {g r : ℕ}

/-- Loops for the generators of the base off the core of a tube, from the point `(1, 1)` of its
boundary torus. -/
abbrev Marks (S : SeifertFibration M) (ε : Bool) (g r : ℕ) :=
  Σ V : S.FibredTube, Generator g r ε → FundamentalGroup ↥V.coreᶜ (boundaryTorus V 1)

section Words

variable {V : S.FibredTube} (y : Generator g r ε → FundamentalGroup ↥V.coreᶜ (boundaryTorus V 1))

/-- The class of a fibre on the boundary torus and loops for the generators of the base. -/
def gen : Option (SeifertClass.Gen ε g r) → FundamentalGroup ↥V.coreᶜ (boundaryTorus V 1)
  | none => torusClass V V.p V.α
  | some a => y (generatorEquiv g r ε a)

/-- The value of the fibre. -/
theorem lift_gen_fibreGen :
    FreeGroup.lift (gen y) SeifertClass.fibreGen = torusClass V V.p V.α :=
  FreeGroup.lift_apply_of

/-- The value of a word in the generators of the base. -/
theorem lift_gen_liftWord (W : FreeGroup (SeifertClass.Gen ε g r)) :
    FreeGroup.lift (gen y) (SeifertClass.liftWord W) =
      FreeGroup.lift y (FreeGroup.map (generatorEquiv g r ε) W) := by
  have h : (FreeGroup.lift (gen y)).comp SeifertClass.liftWord =
      (FreeGroup.lift y).comp (FreeGroup.map (generatorEquiv g r ε)) :=
    FreeGroup.ext_hom _ _ fun a => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, SeifertClass.liftWord, FreeGroup.map.of,
        FreeGroup.map.of, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      rfl
  exact DFunLike.congr_fun h W

/-- The relator that a generator of the base conjugates the fibre to itself or to its inverse. -/
theorem lift_gen_conj_iff (a : SeifertClass.Gen ε g r) :
    FreeGroup.lift (gen y) (FreeGroup.of (some a) * SeifertClass.fibreGen *
        (FreeGroup.of (some a))⁻¹ * SeifertClass.fibreGen ^ (-(SeifertClass.baseSign a : ℤ))) = 1 ↔
      (y (generatorEquiv g r ε a))⁻¹ * torusClass V V.p V.α * y (generatorEquiv g r ε a) =
        torusClass V V.p V.α ^ ((generatorEquiv g r ε a).sign : ℤ) := by
  simp only [map_mul, map_inv, map_zpow, lift_gen_fibreGen, FreeGroup.lift_apply_of]
  rw [← Subgroup.mem_bot, conj_mem_iff, Subgroup.mem_bot, zpow_neg, mul_inv_eq_one,
    sign_generatorEquiv]
  rfl

/-- The relator of a cone point. -/
theorem lift_gen_cone (α : Fin r → ℕ) (β : Fin r → ℤ) (i : Fin r) :
    FreeGroup.lift (gen y) (SeifertClass.liftWord (SeifertClass.coneWord ε g α i) *
      SeifertClass.fibreGen ^ β i) = y (.a i) ^ α i * torusClass V V.p V.α ^ β i := by
  rw [map_mul, map_zpow, lift_gen_fibreGen, lift_gen_liftWord, SeifertClass.coneWord, map_pow,
    map_pow, FreeGroup.map.of, FreeGroup.lift_apply_of, generatorEquiv_cone]

/-- The long relator. -/
theorem lift_gen_base_iff (b : ℤ) (m : FundamentalGroup ↥V.coreᶜ (boundaryTorus V 1)) :
    FreeGroup.lift (gen y) (SeifertClass.liftWord (SeifertClass.baseWord ε g r) *
        SeifertClass.fibreGen ^ (-b)) = m ↔
      FreeGroup.lift y (orbifoldWord g r ε) = m * torusClass V V.p V.α ^ b := by
  rw [map_mul, map_zpow, lift_gen_fibreGen, lift_gen_liftWord, map_baseWord, zpow_neg,
    mul_inv_eq_iff_eq_mul]

end Words

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- The tether of a marked presentation. -/
def tether (D : SeifertClass.MarkedPresentation o S ε g α β b) :
    Path D.basePoint (boundaryTorus D.tube 1) :=
  D.tether.cast rfl (Subtype.ext D.torusPoint_eq.symm)

/-- The generators of a marked presentation, moved along the tether. -/
def movedGen (D : SeifertClass.MarkedPresentation o S ε g α β b) (x : Generator g r ε) :
    FundamentalGroup ↥D.tube.coreᶜ (boundaryTorus D.tube 1) :=
  fundamentalGroupMulEquivOfPath (tether D) (D.gen (some ((generatorEquiv g r ε).symm x)))

/-- A tethered loop on the boundary torus, moved along the tether. -/
theorem move_torusLoop (D : SeifertClass.MarkedPresentation o S ε g α β b)
    (γ : Path D.torusPoint D.torusPoint) (m n : ℤ)
    (h : ∀ t : I, (γ t : M) = D.tube.boundaryPoint (torusLoop m n t)) :
    fundamentalGroupMulEquivOfPath (tether D) (fromPath (Path.Homotopic.Quotient.mk
      ((D.tether.trans γ).trans D.tether.symm))) = torusClass D.tube m n := by
  have e : boundaryTorus D.tube 1 = D.torusPoint := Subtype.ext D.torusPoint_eq.symm
  refine (move_tethered (tether D) (γ.cast e e)).trans ?_
  exact congrArg (fun δ => fromPath (Path.Homotopic.Quotient.mk δ))
    (Path.ext (funext fun t => Subtype.ext (h t)))

/-- The fibre and the generators of a marked presentation, moved along the tether. -/
theorem move_gen (D : SeifertClass.MarkedPresentation o S ε g α β b)
    (x : Option (SeifertClass.Gen ε g r)) :
    fundamentalGroupMulEquivOfPath (tether D) (D.gen x) = gen (movedGen D) x := by
  cases x with
  | none =>
    rw [D.gen_none]
    refine move_torusLoop D D.torusFibre _ _ fun t => (D.torusFibre_eq t).trans ?_
    refine congrArg _ (Prod.ext (Circle.exp_intCast_mul _ _).symm ?_)
    simp [torusLoop, D.α_eq]
  | some a =>
    exact congrArg (fun a => fundamentalGroupMulEquivOfPath (tether D) (D.gen (some a)))
      ((generatorEquiv g r ε).symm_apply_apply a).symm

/-- The value of a word at a marked presentation, moved along the tether. -/
theorem move_lift (D : SeifertClass.MarkedPresentation o S ε g α β b)
    (w : FreeGroup (Option (SeifertClass.Gen ε g r))) :
    fundamentalGroupMulEquivOfPath (tether D) (FreeGroup.lift D.gen w) =
      FreeGroup.lift (gen (movedGen D)) w := by
  have h : (fundamentalGroupMulEquivOfPath (tether D)).toMonoidHom.comp (FreeGroup.lift D.gen) =
      FreeGroup.lift (gen (movedGen D)) :=
    FreeGroup.ext_hom _ _ fun x => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      exact move_gen D x
  exact DFunLike.congr_fun h w

/-- The reflected tube of a marked presentation for the reversed orientation, and its generators,
moved along the tether. -/
def marks (D : SeifertClass.MarkedPresentation (-o) S ε g α β b) : Marks S ε g r :=
  ⟨reflect D.tube, fun x => reflectGroup D.tube (movedGen D x)⟩

/-- If the fibration has the invariants of a marked presentation, the generators of the presentation
are official marked generators at the reflected tube. -/
theorem isMarkedPresentation_marks
    (h : S.HasInvariants o ⟨b, ε, g, Finset.univ.val.map fun i => (α i, β i)⟩)
    (D : SeifertClass.MarkedPresentation (-o) S ε g α β b) :
    IsMarkedPresentation o (marks D).1 b (fun i => (α i, β i)) (marks D).2 := by
  refine isMarkedPresentation_reflect_iff.2
    ⟨h, D.isPositive, D.α_eq, fun x => ?_, fun i => ?_, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := (generatorEquiv g r ε).surjective x
    rw [← lift_gen_conj_iff, ← move_lift, D.lift_conj, MulEquiv.map_one]
  · rw [← lift_gen_cone, ← move_lift, D.lift_coneWord, MulEquiv.map_one]
  · rw [← lift_gen_base_iff, ← move_lift, D.lift_baseWord]
    refine move_torusLoop D D.meridian 1 0 fun t => (D.meridian_eq t).trans ?_
    refine congrArg _ (Prod.ext ?_ ?_) <;> simp [torusLoop]
  · refine ⟨(seifertGroupEquiv ε g α β b).symm.trans (D.presentation.trans
      (fundamentalGroupMulEquivOfPath ((tether D).map continuous_subtype_val))), fun x => ?_⟩
    obtain ⟨x, rfl⟩ := (Equiv.optionCongr (generatorEquiv g r ε)).surjective x
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, Equiv.optionCongr_apply,
      ← seifertGroupEquiv_of α β b, MulEquiv.symm_apply_apply, D.presentation_of]
    refine (map_fundamentalGroupMulEquivOfPath
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥D.tube.coreᶜ, M)) (tether D) _).symm.trans
      (congrArg _ ((move_gen D x).trans ?_))
    cases x <;> rfl

/-- A marked presentation with a constant tether whose generators are official marked generators at
the reflected tube. -/
theorem exists_movedGen_eq {V : S.FibredTube}
    {y : Generator g r ε → FundamentalGroup ↥V.coreᶜ (boundaryTorus V 1)}
    (h : IsMarkedPresentation o (reflect V) b (fun i => (α i, β i)) fun x => reflectGroup V (y x)) :
    ∃ D : SeifertClass.MarkedPresentation (-o) S ε g α β b, marks D =
      ⟨reflect V, fun x => reflectGroup V (y x)⟩ := by
  obtain ⟨-, h2, h1, h3, h4, h5, e, h6⟩ := isMarkedPresentation_reflect_iff.1 h
  refine ⟨{
    tube := V
    α_eq := h1
    isPositive := h2
    basePoint := boundaryTorus V 1
    torusPoint := boundaryTorus V 1
    torusPoint_eq := rfl
    tether := Path.refl _
    torusFibre := (torusLoop V.p V.α).map (boundaryTorus V).continuous
    torusFibre_eq t := congrArg V.boundaryPoint (Prod.ext (Circle.exp_intCast_mul _ _)
      (by simp [torusLoop, h1]))
    meridian := (torusLoop 1 0).map (boundaryTorus V).continuous
    meridian_eq t := congrArg V.boundaryPoint (Prod.ext (by simp [torusLoop]) (by simp [torusLoop]))
    gen := gen y
    gen_none := (refl_tethered _).symm
    lift_conj a := (lift_gen_conj_iff y a).mpr (h3 _)
    lift_coneWord i := (lift_gen_cone y α β i).trans (h4 i)
    lift_baseWord := ((lift_gen_base_iff y b _).mpr h5).trans (refl_tethered _).symm
    presentation := (seifertGroupEquiv ε g α β b).trans e
    presentation_of a := by
      rw [MulEquiv.trans_apply, seifertGroupEquiv_of, h6]
      cases a <;> rfl }, Sigma.ext rfl (heq_of_eq (funext fun x => congrArg (reflectGroup V) ?_))⟩
  refine (fundamentalGroupMulEquivOfPath_refl _).trans ?_
  exact congrArg y ((generatorEquiv g r ε).apply_symm_apply x)

/-- **Official marked generators** of a fibration with the given invariants are exactly the
generators of the marked presentations of the proofs for the reversed orientation, moved along the
tethers and read at the reflected tubes. -/
theorem isMarkedPresentation_iff {m : Marks S ε g r} :
    IsMarkedPresentation o m.1 b (fun i => (α i, β i)) m.2 ↔
      S.HasInvariants o ⟨b, ε, g, Finset.univ.val.map fun i => (α i, β i)⟩ ∧
        m ∈ Set.range (marks (o := o) (α := α) (β := β) (b := b)) := by
  refine ⟨fun h => ⟨h.hasInvariants, ?_⟩, fun ⟨h, D, hD⟩ => hD ▸ isMarkedPresentation_marks h D⟩
  obtain ⟨W, z⟩ := m
  obtain ⟨V, rfl⟩ : ∃ V, reflect V = W := ⟨reflect W, reflect_reflect W⟩
  obtain ⟨y, rfl⟩ : ∃ y : Generator g r ε → _, (fun x => reflectGroup V (y x)) = z :=
    ⟨fun x => (reflectGroup V).symm (z x), funext fun x => (reflectGroup V).apply_symm_apply _⟩
  exact exists_movedGen_eq h

end Published3.Links.MarkedPresentation
