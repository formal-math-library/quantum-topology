import Canon.AlgebraicTopology.StableHomotopy.DiscreteTheory
import Canon.Lemmas.StableHomotopy.EquivariantPreadditive
import Canon.Lemmas.StableHomotopy.FiberExact
import Canon.Lemmas.StableHomotopy.Roofs

/-!
# Exactness of classes of maps into an equivariant homotopy fibre

For an equivariant map `f : X → Y` of naive `G`-spectra and every `G`-spectrum `B`, a class of
Borel maps `B → X` lifts to the homotopy fibre of `f` exactly when its composite with `f` is zero.

## Main results

* `GSpectrum.map_fiberProjection_comp_map`: the composite `fiber f → X → Y` is zero.
* `GSpectrum.exists_comp_fiberProjection_eq_iff`: exactness at `[B, X]`.
-/

universe u

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A A' B X Y Y' : GSpectrum.{u} G}

/-- Two equivariant maps are equivariantly homotopic when a homotopy between them is equivariant
at each time. -/
def IsEquivariantlyHomotopic (f g : A ⟶ Y) : Prop :=
  ∃ h : SequentialSpectrum.Homotopy f.hom g.hom, ∀ n γ a,
    SequentialSpectrum.Hom.app h.hom n (A.act n γ a) =
      Y.pathSpectrum.act n γ (SequentialSpectrum.Hom.app h.hom n a)

namespace IsEquivariantlyHomotopic

variable {f g k : A ⟶ Y}

/-- An equivariant map is equivariantly homotopic to itself. -/
theorem refl (f : A ⟶ Y) : IsEquivariantlyHomotopic f f :=
  ⟨SequentialSpectrum.Homotopy.refl f.hom, fun n γ a =>
    ContinuousMap.ext fun _ => f.hom_act n γ a⟩

/-- The reverse of an equivariant homotopy is equivariant. -/
theorem symm (h : IsEquivariantlyHomotopic f g) : IsEquivariantlyHomotopic g f := by
  obtain ⟨h, hh⟩ := h
  exact ⟨h.symm, fun n γ a => ContinuousMap.ext fun r =>
    congrArg (fun p : C(I, Y.space n) => p (unitInterval.symm r)) (hh n γ a)⟩

/-- The concatenation of two equivariant homotopies is equivariant. -/
theorem trans (h₁ : IsEquivariantlyHomotopic f g) (h₂ : IsEquivariantlyHomotopic g k) :
    IsEquivariantlyHomotopic f k := by
  obtain ⟨h₁, hh₁⟩ := h₁
  obtain ⟨h₂, hh₂⟩ := h₂
  refine ⟨h₁.trans h₂, fun n γ a => ContinuousMap.ext fun r => ?_⟩
  show ((h₁.level n).trans (h₂.level n)) (r, A.act n γ a) =
    Y.act n γ (((h₁.level n).trans (h₂.level n)) (r, a))
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  exacts [congrArg (fun p : C(I, Y.space n) => p _) (hh₁ n γ a),
    congrArg (fun p : C(I, Y.space n) => p _) (hh₂ n γ a)]

/-- Equivariant homotopies may be composed with an equivariant map into the source. -/
theorem whiskerLeft (t : A' ⟶ A) (h : IsEquivariantlyHomotopic f g) :
    IsEquivariantlyHomotopic (t ≫ f) (t ≫ g) := by
  obtain ⟨h, hh⟩ := h
  exact ⟨h.whiskerLeft t.hom, fun n γ a =>
    (congrArg (SequentialSpectrum.Hom.app h.hom n) (t.hom_act n γ a)).trans (hh n γ _)⟩

/-- Equivariant homotopies may be composed with an equivariant map out of the target. -/
theorem whiskerRight (h : IsEquivariantlyHomotopic f g) (φ : Y ⟶ Y') :
    IsEquivariantlyHomotopic (f ≫ φ) (g ≫ φ) := by
  obtain ⟨h, hh⟩ := h
  refine ⟨h.whiskerRight φ.hom, fun n γ a => ContinuousMap.ext fun r => ?_⟩
  exact (congrArg (fun p : C(I, Y.space n) => SequentialSpectrum.Hom.app φ.hom n (p r))
    (hh n γ a)).trans (φ.hom_act n γ _)

/-- The two ends of a map into the path `G`-spectrum are equivariantly homotopic. -/
theorem of_path (H : A ⟶ Y.pathSpectrum) :
    IsEquivariantlyHomotopic (H ≫ Y.pathEval 0) (H ≫ Y.pathEval 1) :=
  ⟨⟨H.hom, rfl, rfl⟩, H.hom_act⟩

end IsEquivariantlyHomotopic

namespace Roof

variable [LocallyCompactSpace G] {R : GSpectrum.{u} G}

omit [LocallyCompactSpace G] in
/-- The property of a roof `R ← A → Y` that its second map becomes equivariantly null-homotopic
after composition with a Borel weak equivalence into `A` is not changed by the two moves. -/
theorem exists_null_iff_of_step {ρ ξ : Roof R Y} (h : Step ρ ξ) :
    (∃ (A' : GSpectrum.{u} G) (t : A' ⟶ ρ.apex),
        borelWeakEquivalences G t ∧ IsEquivariantlyHomotopic (t ≫ ρ.fwd) 0) ↔
      ∃ (A' : GSpectrum.{u} G) (t : A' ⟶ ξ.apex),
        borelWeakEquivalences G t ∧ IsEquivariantlyHomotopic (t ≫ ξ.fwd) 0 := by
  cases h with
  | refine w hw p t₂ ht₂ =>
    constructor
    · rintro ⟨A', t, ht, N⟩
      have e : IsEquivariantlyHomotopic (homotopyPullbackFst t t₂ ≫ t)
          (homotopyPullbackSnd t t₂ ≫ t₂) :=
        ⟨⟨(homotopyPullbackPath t t₂).hom,
          congrArg Hom.hom (homotopyPullbackPath_pathEval_zero t t₂),
          congrArg Hom.hom (homotopyPullbackPath_pathEval_one t t₂)⟩,
          (homotopyPullbackPath t t₂).hom_act⟩
      refine ⟨_, homotopyPullbackSnd t t₂, borelWeakEquivalences_homotopyPullbackSnd t t₂ ht, ?_⟩
      have h₁ := (e.whiskerRight p).symm
      have h₂ := N.whiskerLeft (homotopyPullbackFst t t₂)
      simp only [Category.assoc, Limits.comp_zero] at h₁ h₂
      exact h₁.trans h₂
    · rintro ⟨A', t, ht, N⟩
      exact ⟨A', t ≫ t₂, (borelWeakEquivalences G).comp_mem _ _ ht ht₂, by
        simpa only [Category.assoc] using N⟩
  | homotopy w hw H =>
    constructor
    · rintro ⟨A', t, ht, N⟩
      refine ⟨A', t, ht, ?_⟩
      have e := (IsEquivariantlyHomotopic.of_path H).whiskerLeft t
      exact e.symm.trans N
    · rintro ⟨A', t, ht, N⟩
      exact ⟨A', t, ht, ((IsEquivariantlyHomotopic.of_path H).whiskerLeft t).trans N⟩

/-- A roof whose morphism in `ho Sh_G` is zero has an equivariantly null-homotopic second map
after composition with a Borel weak equivalence into its apex. -/
theorem exists_null (ρ : Roof R Y) (h : ρ.toHom = 0) :
    ∃ (A' : GSpectrum.{u} G) (t : A' ⟶ ρ.apex),
      borelWeakEquivalences G t ∧ IsEquivariantlyHomotopic (t ≫ ρ.fwd) 0 := by
  let ξ : Roof R Y := ⟨R, 𝟙 R, (borelWeakEquivalences G).id_mem R, 0⟩
  have hξ : ξ.toHom = 0 := (toHom_eq_iff ξ 0).2 (by
    show (toBorelHomotopyCategory G).map (0 : R ⟶ Y) = _
    rw [Functor.map_zero, Limits.comp_zero])
  refine (iff_of_toHom_eq (P := fun ρ' : Roof R Y =>
    ∃ (A' : GSpectrum.{u} G) (t : A' ⟶ ρ'.apex),
      borelWeakEquivalences G t ∧ IsEquivariantlyHomotopic (t ≫ ρ'.fwd) 0)
    (fun ρ₁ ρ₂ hs => exists_null_iff_of_step hs) (h.trans hξ.symm)).2 ?_
  refine ⟨R, 𝟙 R, (borelWeakEquivalences G).id_mem R, ?_⟩
  rw [Category.id_comp]
  exact .refl _

omit [LocallyCompactSpace G] in
/-- The morphism of a roof followed by a map is the morphism of the composite roof. -/
theorem toHom_comp_map (ρ : Roof R X) (f : X ⟶ Y) :
    ρ.toHom ≫ (toBorelHomotopyCategory G).map f = (ρ.comp f).toHom :=
  (Category.assoc _ _ _).trans (congrArg _ (Functor.map_comp _ _ _).symm)

end Roof

variable [LocallyCompactSpace G] (f : X ⟶ Y)

/-- The composite `fiber f → X → Y` is zero in `ho Sh_G`: the paths of the fibre are an
equivariant null-homotopy. -/
theorem map_fiberProjection_comp_map :
    (toBorelHomotopyCategory G).map (fiberProjection f) ≫
      (toBorelHomotopyCategory G).map f = 0 := by
  rw [← Functor.map_comp]
  refine (eq_in_ho_of_homotopy (f := fiberProjection f ≫ f) (g := 0)
    ⟨SequentialSpectrum.fiberPath f.hom, ?_, ?_⟩ fun _ _ _ => rfl).trans (Functor.map_zero _ _ _)
  · exact SequentialSpectrum.hom_ext fun n q => q.2.1
  · exact SequentialSpectrum.hom_ext fun n q => q.2.2

/-- A class of maps `B → X` of `ho Sh_G` is the composite of a class of maps into the homotopy
fibre of `f : X → Y` with the projection exactly when its composite with `f` is zero. -/
theorem exists_comp_fiberProjection_eq_iff (φ : BorelHomotopyClasses B X) :
    (∃ ψ : BorelHomotopyClasses B (fiber f),
        ψ ≫ (toBorelHomotopyCategory G).map (fiberProjection f) = φ) ↔
      φ ≫ (toBorelHomotopyCategory G).map f = 0 := by
  constructor
  · rintro ⟨ψ, rfl⟩
    rw [Category.assoc, map_fiberProjection_comp_map, Limits.comp_zero]
  · intro h
    obtain ⟨ρ, rfl⟩ := Roof.exists_toHom_eq φ
    obtain ⟨A', t, ht, N, hN⟩ :=
      (ρ.comp f).exists_null ((ρ.toHom_comp_map f).symm.trans h)
    let N' : SequentialSpectrum.Homotopy ((t ≫ ρ.fwd).hom ≫ f.hom) 0 := N
    let L : A' ⟶ fiber f := ⟨SequentialSpectrum.fiberLift f.hom (t ≫ ρ.fwd).hom N',
      fun n γ a => ContinuousMap.MappingFiber.ext ((t ≫ ρ.fwd).hom_act n γ a)
        fun r => congrArg (fun p : C(I, Y.space n) => p r) (hN n γ a)⟩
    refine ⟨(⟨A', t ≫ ρ.back, (borelWeakEquivalences G).comp_mem _ _ ht ρ.back_mem, L⟩ :
      Roof B (fiber f)).toHom, ?_⟩
    rw [Roof.toHom_comp_map]
    exact (Roof.toHom_eq_of_step
      (Roof.Step.refine ρ.back ρ.back_mem ρ.fwd t ht)).symm

end GSpectrum
