import Canon.Lemmas.StableHomotopy.FiberInvariance
import Canon.Lemmas.StableHomotopy.Preadditive

/-!
# Exactness of the classes of maps into a homotopy fibre

For a map of spectra `f : X → Y` with homotopy fibre `fiber f` and every spectrum `B`, the
sequence `[B, fiber f] → [B, X] → [B, Y]` of classes of maps in the homotopy category `ho S` is
exact at `[B, X]`: the composite is zero, and a class whose image in `[B, Y]` is zero is the
image of a class of maps into the homotopy fibre.  The proof writes a class as a roof
`B ← A → X`; a roof whose class is zero has a null-homotopic second map after composition with
a weak equivalence into its apex, and a map with a null-homotopy of its image lifts to the
homotopy fibre.

## Main results

* `SequentialSpectrum.Homotopy.symm`, `SequentialSpectrum.Homotopy.trans`: homotopies of maps of
  spectra are reversed and concatenated.
* `SequentialSpectrum.Roof.exists_homotopy_zero`: a roof whose morphism in `ho S` is zero has a
  null-homotopic second map after composition with a weak equivalence.
* `SequentialSpectrum.fiberLift`: the map into the homotopy fibre given by a map and a
  null-homotopy of its image.
* `SequentialSpectrum.exists_comp_map_fiberProj_eq`: exactness at `[B, X]`.
-/

universe u

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace SequentialSpectrum

variable {A A' X Y Y' : SequentialSpectrum.{u}}

namespace Homotopy

variable {f g k : A ⟶ Y}

/-- The constant homotopy of a map of spectra. -/
def refl (f : A ⟶ Y) : Homotopy f f where
  hom := f ≫ Y.pathConst
  eval_zero := rfl
  eval_one := rfl

/-- A homotopy of maps of spectra composed with a map into the source. -/
def whiskerLeft (t : A' ⟶ A) (h : Homotopy f g) : Homotopy (t ≫ f) (t ≫ g) where
  hom := t ≫ h.hom
  eval_zero := (Category.assoc _ _ _).trans (congrArg (t ≫ ·) h.eval_zero)
  eval_one := (Category.assoc _ _ _).trans (congrArg (t ≫ ·) h.eval_one)

/-- A homotopy of maps of spectra composed with a map out of the target. -/
def whiskerRight (h : Homotopy f g) (φ : Y ⟶ Y') : Homotopy (f ≫ φ) (g ≫ φ) where
  hom := h.hom ≫ pathMap φ
  eval_zero := congrArg (· ≫ φ) h.eval_zero
  eval_one := congrArg (· ≫ φ) h.eval_one

/-- The homotopy of maps of spaces on the `n`-th spaces of a homotopy of maps of spectra. -/
def level (h : Homotopy f g) (n : ℕ) : ContinuousMap.Homotopy (Hom.app f n) (Hom.app g n) where
  toFun q := Hom.app h.hom n q.2 q.1
  continuous_toFun := continuous_eval.comp
    (((Hom.app h.hom n).continuous.comp continuous_snd).prodMk continuous_fst)
  map_zero_left x := congrArg (fun φ : A ⟶ Y => Hom.app φ n x) h.eval_zero
  map_one_left x := congrArg (fun φ : A ⟶ Y => Hom.app φ n x) h.eval_one

/-- The homotopies on the `n`-th spaces fix the base point. -/
theorem level_base (h : Homotopy f g) (n : ℕ) (r : I) : h.level n (r, A.base n) = Y.base n :=
  congrArg (fun p : C(I, Y.space n) => p r) (h.hom.app_base n)

/-- The homotopies on the spaces commute with the structure maps of the spectra. -/
theorem level_structMap (h : Homotopy f g) (n : ℕ) (r s : I) (x : A.space n) :
    h.level (n + 1) (r, A.structMap n (s, x)) = Y.structMap n (s, h.level n (r, x)) :=
  congrArg (fun p : C(I, Y.space (n + 1)) => p r) (h.hom.app_structMap n s x)

/-- The reverse of a homotopy of maps of spectra. -/
def symm (h : Homotopy f g) : Homotopy g f :=
  ofLevelwise
    (fun n => ⟨fun q => (h.level n).symm (q.2, q.1),
      (h.level n).symm.continuous.comp (continuous_snd.prodMk continuous_fst)⟩)
    (fun n _ => h.level_base n _)
    (fun n s x _ => h.level_structMap n _ s x)
    (fun n x => (h.level n).symm.apply_zero x)
    (fun n x => (h.level n).symm.apply_one x)

/-- The concatenation of two homotopies of maps of spectra. -/
def trans (h₁ : Homotopy f g) (h₂ : Homotopy g k) : Homotopy f k :=
  ofLevelwise
    (fun n => ⟨fun q => ((h₁.level n).trans (h₂.level n)) (q.2, q.1),
      ((h₁.level n).trans (h₂.level n)).continuous.comp (continuous_snd.prodMk continuous_fst)⟩)
    (fun n r => by
      show ((h₁.level n).trans (h₂.level n)) (r, A.base n) = Y.base n
      rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs
      exacts [h₁.level_base n _, h₂.level_base n _])
    (fun n s x r => by
      show ((h₁.level (n + 1)).trans (h₂.level (n + 1))) (r, A.structMap n (s, x)) =
        Y.structMap n (s, ((h₁.level n).trans (h₂.level n)) (r, x))
      rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
      split_ifs
      exacts [h₁.level_structMap n _ s x, h₂.level_structMap n _ s x])
    (fun n x => ((h₁.level n).trans (h₂.level n)).apply_zero x)
    (fun n x => ((h₁.level n).trans (h₂.level n)).apply_one x)

end Homotopy

namespace Roof

variable {R : SequentialSpectrum.{u}}

/-- The property of a roof `R ← A → Y` that its second map becomes null-homotopic after
composition with a weak equivalence into `A` is not changed by the two moves. -/
theorem exists_homotopy_zero_iff_of_step {ρ ξ : Roof R Y} (h : Step ρ ξ) :
    (∃ (A' : SequentialSpectrum.{u}) (t : A' ⟶ ρ.apex),
        weakEquivalences t ∧ Nonempty (Homotopy (t ≫ ρ.fwd) 0)) ↔
      ∃ (A' : SequentialSpectrum.{u}) (t : A' ⟶ ξ.apex),
        weakEquivalences t ∧ Nonempty (Homotopy (t ≫ ξ.fwd) 0) := by
  cases h with
  | refine w hw p t₂ ht₂ =>
    constructor
    · rintro ⟨A', t, ht, ⟨N⟩⟩
      have e : Homotopy (homotopyPullbackFst t t₂ ≫ t) (homotopyPullbackSnd t t₂ ≫ t₂) :=
        ⟨homotopyPullbackPath t t₂, homotopyPullbackPath_pathEval_zero t t₂,
          homotopyPullbackPath_pathEval_one t t₂⟩
      have e₁ : Homotopy (homotopyPullbackSnd t t₂ ≫ t₂ ≫ p)
          (homotopyPullbackFst t t₂ ≫ t ≫ p) := (e.whiskerRight p).symm
      have e₂ : Homotopy (homotopyPullbackFst t t₂ ≫ t ≫ p) 0 :=
        N.whiskerLeft (homotopyPullbackFst t t₂)
      exact ⟨_, homotopyPullbackSnd t t₂, weakEquivalences_homotopyPullbackSnd t₂ ht,
        ⟨e₁.trans e₂⟩⟩
    · rintro ⟨A', t, ht, ⟨N⟩⟩
      exact ⟨A', t ≫ t₂, weakEquivalences.comp_mem _ _ ht ht₂, ⟨N⟩⟩
  | homotopy w hw N₀ =>
    constructor
    · rintro ⟨A', t, ht, ⟨N⟩⟩
      have e : Homotopy (t ≫ N₀ ≫ Y.pathEval 0) (t ≫ N₀ ≫ Y.pathEval 1) := ⟨t ≫ N₀, rfl, rfl⟩
      exact ⟨A', t, ht, ⟨e.symm.trans N⟩⟩
    · rintro ⟨A', t, ht, ⟨N⟩⟩
      have e : Homotopy (t ≫ N₀ ≫ Y.pathEval 0) (t ≫ N₀ ≫ Y.pathEval 1) := ⟨t ≫ N₀, rfl, rfl⟩
      exact ⟨A', t, ht, ⟨e.trans N⟩⟩

/-- A roof `R ← A → Y` whose morphism in the homotopy category `ho S` is zero has a
null-homotopic second map after composition with a weak equivalence into `A`. -/
theorem exists_homotopy_zero (ρ : Roof R Y) (h : ρ.toHom = 0) :
    ∃ (A' : SequentialSpectrum.{u}) (t : A' ⟶ ρ.apex),
      weakEquivalences t ∧ Nonempty (Homotopy (t ≫ ρ.fwd) 0) := by
  let ξ : Roof R Y := ⟨R, 𝟙 R, weakEquivalences.id_mem R, 0⟩
  have hξ : ξ.toHom = 0 := (toHom_eq_iff ξ 0).2 (by
    show toHomotopyCategory.map (0 : R ⟶ Y) = _
    rw [Functor.map_zero, Limits.comp_zero])
  refine (iff_of_toHom_eq (P := fun ρ' : Roof R Y =>
    ∃ (A' : SequentialSpectrum.{u}) (t : A' ⟶ ρ'.apex),
      weakEquivalences t ∧ Nonempty (Homotopy (t ≫ ρ'.fwd) 0))
    (fun ρ₁ ρ₂ hs => exists_homotopy_zero_iff_of_step hs) (h.trans hξ.symm)).2 ?_
  exact ⟨R, 𝟙 R, weakEquivalences.id_mem R, ⟨Homotopy.refl _⟩⟩

end Roof

variable (f : X ⟶ Y)

/-- The map into the homotopy fibre of `f : X → Y` given by a map `g : A → X` and a
null-homotopy of `g ≫ f`: a point goes to its image under `g` with the track of the
null-homotopy. -/
def fiberLift (g : A ⟶ X) (N : Homotopy (g ≫ f) 0) : A ⟶ fiber f where
  app n := ⟨fun a => ⟨(Hom.app g n a, Hom.app N.hom n a),
      congrArg (fun φ : A ⟶ Y => Hom.app φ n a) N.eval_zero,
      congrArg (fun φ : A ⟶ Y => Hom.app φ n a) N.eval_one⟩,
    Continuous.subtype_mk ((Hom.app g n).continuous.prodMk (Hom.app N.hom n).continuous) _⟩
  app_base n := ContinuousMap.MappingFiber.ext (g.app_base n)
    fun r => congrArg (fun p : C(I, Y.space n) => p r) (N.hom.app_base n)
  app_structMap n t a := ContinuousMap.MappingFiber.ext (g.app_structMap n t a)
    fun r => congrArg (fun p : C(I, Y.space (n + 1)) => p r) (N.hom.app_structMap n t a)

/-- The composite `fiber f → X → Y` is zero in the homotopy category. -/
theorem map_fiberProj_comp_map :
    toHomotopyCategory.map (fiberProj f) ≫ toHomotopyCategory.map f = 0 := by
  rw [← Functor.map_comp, map_fiberProj_comp]
  exact map_toPoint_comp _

/-- The sequence `[B, fiber f] → [B, X] → [B, Y]` of classes of maps in the homotopy category is
exact at `[B, X]`: a class of maps `B → X` whose composite with `f : X → Y` is zero is the
composite of a class of maps `B → fiber f` with the projection of the homotopy fibre. -/
theorem exists_comp_map_fiberProj_eq {B : SequentialSpectrum.{u}} (φ : HomotopyClasses B X)
    (h : φ ≫ toHomotopyCategory.map f = 0) :
    ∃ ψ : HomotopyClasses B (fiber f), ψ ≫ toHomotopyCategory.map (fiberProj f) = φ := by
  obtain ⟨ρ, rfl⟩ := Roof.exists_toHom_eq φ
  obtain ⟨A', t, ht, ⟨N⟩⟩ := (ρ.comp f).exists_homotopy_zero ((ρ.toHom_comp f).trans h)
  have N' : Homotopy ((t ≫ ρ.fwd) ≫ f) 0 := N
  refine ⟨(⟨A', t ≫ ρ.back, weakEquivalences.comp_mem _ _ ht ρ.back_mem,
    fiberLift f (t ≫ ρ.fwd) N'⟩ : Roof B (fiber f)).toHom, ?_⟩
  rw [← Roof.toHom_comp]
  exact (Roof.toHom_eq_of_step (Roof.Step.refine ρ.back ρ.back_mem ρ.fwd t ht)).symm

/-- A class of maps `B → X` is the composite of a class of maps into the homotopy fibre of
`f : X → Y` with the projection if and only if its composite with `f` is zero. -/
theorem exists_comp_map_fiberProj_eq_iff {B : SequentialSpectrum.{u}}
    (φ : HomotopyClasses B X) :
    (∃ ψ : HomotopyClasses B (fiber f), ψ ≫ toHomotopyCategory.map (fiberProj f) = φ) ↔
      φ ≫ toHomotopyCategory.map f = 0 :=
  ⟨fun ⟨ψ, hψ⟩ => by
    rw [← hψ, Category.assoc, map_fiberProj_comp_map, Limits.comp_zero],
    exists_comp_map_fiberProj_eq f φ⟩

end SequentialSpectrum
