import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LaterMembers
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Delayed projective systems

The members of a Weil system, each one step later and after zero, form a Weil system. The transition
maps are a map to it. For a constructible `ℓ`-adic sheaf this map has a left inverse up to `ℓ`.

## Main definitions

* `WebsterWilliamson.delaySystem S F R`: the delayed systems.
* `WebsterWilliamson.toDelaySystem S F R`: the transition maps.

## Main results

* `WebsterWilliamson.exists_toDelaySystem_comp`: the left inverse.
* `WebsterWilliamson.exists_sub_delaySystem_eq`: the series of maps that come later and later
  converge.
-/

open CategoryTheory Limits Opposite ZeroObject

noncomputable section

namespace WebsterWilliamson

section

variable {A : Type*} [Category* A] [HasZeroMorphisms A] [HasZeroObject A]

/-- The projective system with the same members, each one step later and after a zero object. -/
def delay (H : ℕᵒᵖ ⥤ A) : ℕᵒᵖ ⥤ A :=
  .ofOpSequence (X := fun | 0 => 0 | m + 1 => H.obj (op m))
    fun | 0 => 0 | m + 1 => H.map (homOfLE m.le_succ).op

namespace delay

variable {H H' : ℕᵒᵖ ⥤ A}

theorem map_succ (m : ℕ) :
    (delay H).map (homOfLE (m + 1).le_succ).op = H.map (homOfLE m.le_succ).op :=
  Functor.ofOpSequence_map_homOfLE_succ _ (m + 1)

/-- A map to a delayed system. -/
def lift (f : ∀ m : ℕ, H.obj (op (m + 1)) ⟶ H'.obj (op m))
    (h : ∀ m : ℕ, H.map (homOfLE (m + 1).le_succ).op ≫ f m =
      f (m + 1) ≫ H'.map (homOfLE m.le_succ).op) : H ⟶ delay H' :=
  .ofOpSequence (fun | 0 => 0 | m + 1 => f m) fun
    | 0 => (isZero_zero A).eq_of_tgt _ _
    | m + 1 => (h m).trans (congrArg (f (m + 1) ≫ ·) (map_succ m).symm)

theorem hom_ext {f g : H ⟶ delay H'} (h : ∀ m : ℕ, f.app (op (m + 1)) = g.app (op (m + 1))) :
    f = g := by
  ext ⟨_ | m⟩
  exacts [(isZero_zero A).eq_of_tgt _ _, h m]

variable (Φ : A ⥤ A)

/-- The map of delayed systems that a map of systems induces. -/
def map (φ : H ⋙ Φ ⟶ H') : delay H ⋙ Φ ⟶ delay H' :=
  lift (fun m ↦ φ.app (op m)) fun m ↦
    (congrArg (Φ.map · ≫ φ.app (op m)) (map_succ m)).trans (φ.naturality _)

theorem isIso_map [Φ.PreservesZeroMorphisms] {φ : H ⋙ Φ ⟶ H'} (hφ : IsIso φ) :
    IsIso (map Φ φ) := by
  have (m : ℕᵒᵖ) : IsIso ((map Φ φ).app m) := by
    obtain ⟨_ | m⟩ := m
    · exact isIso_of_source_target_iso_zero _ (Φ.map_isZero (isZero_zero A)).isoZero (.refl 0)
    · exact inferInstanceAs (IsIso (φ.app (op m)))
  exact NatIso.isIso_of_isIso_app _

end delay

end

open QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

/-- The Weil system with the same members, each one step later and after zero. -/
def delaySystem : WeilSystem S F R ⥤ WeilSystem S F R where
  obj V := ⟨⟨delay V.obj.a, delay.map _ V.obj.str⟩,
    have : ((LisseEtale.conj (FiniteField.frobeniusAlgEquivOfAlgebraic k
      F).symm).sheafPushforwardContinuous (ModuleCat.{0} R) (lisseEtaleTopology S F)
        (lisseEtaleTopology S F)).PreservesZeroMorphisms := { }
    delay.isIso_map _ V.property⟩
  map f := ObjectProperty.homMk
    ⟨delay.map (𝟭 _) f.hom.f, delay.hom_ext fun m ↦ congr(($(f.hom.h)).app (op m))⟩
  map_id _ := ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (delay.hom_ext fun _ ↦ rfl))
  map_comp _ _ := ObjectProperty.hom_ext _
    (Endofunctor.Algebra.Hom.ext (delay.hom_ext fun _ ↦ rfl))

instance : (delaySystem S F R).Additive where
  map_add := ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (delay.hom_ext fun _ ↦ rfl))

theorem isZero_delaySystem :
    IsZero ((delaySystem S F R ⋙ forgetSystem S F R) ⋙ (evaluation _ _).obj (op 0)) :=
  Functor.isZero _ fun _ ↦ isZero_zero (Sheaf (lisseEtaleTopology S F) _)

instance : PreservesFiniteLimits (delaySystem S F R) where
  preservesFiniteLimits J _ _ :=
    have : PreservesLimitsOfShape J (delaySystem S F R ⋙ forgetSystem S F R) :=
      preservesLimitsOfShape_of_evaluation _ _ fun
        | op 0 => Functor.preservesLimitsOfShape_of_isZero _ (isZero_delaySystem S F R) _
        | op (m + 1) => inferInstanceAs (PreservesLimitsOfShape J
          (forgetSystem S F R ⋙ (evaluation _ _).obj (op m)))
    have : ReflectsLimitsOfShape J (forgetSystem S F R) :=
      reflectsLimitsOfShape_of_reflectsIsomorphisms
    preservesLimitsOfShape_of_reflects_of_preserves _ (forgetSystem S F R)

instance : PreservesFiniteColimits (delaySystem S F R) where
  preservesFiniteColimits J _ _ :=
    have : PreservesColimitsOfShape J (delaySystem S F R ⋙ forgetSystem S F R) :=
      preservesColimitsOfShape_of_evaluation _ _ fun
        | op 0 => Functor.preservesColimitsOfShape_of_isZero _ (isZero_delaySystem S F R) _
        | op (m + 1) => inferInstanceAs (PreservesColimitsOfShape J
          (forgetSystem S F R ⋙ (evaluation _ _).obj (op m)))
    have : ReflectsColimitsOfShape J (forgetSystem S F R) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    preservesColimitsOfShape_of_reflects_of_preserves _ (forgetSystem S F R)

/-- The transition maps, as a map to the delayed system. -/
def toDelaySystem : 𝟭 _ ⟶ delaySystem S F R where
  app V := ObjectProperty.homMk
    { f := delay.lift (fun m ↦ V.obj.a.map (homOfLE m.le_succ).op) fun _ ↦ rfl
      h := delay.hom_ext fun m ↦ V.obj.str.naturality (homOfLE m.le_succ).op }
  naturality _ _ f := ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (delay.hom_ext fun m ↦
    (f.hom.f.naturality (homOfLE m.le_succ).op).symm))

variable {S F R}

/-- The transition maps of a constructible `ℓ`-adic sheaf have a left inverse up to `ℓ`. -/
theorem exists_toDelaySystem_comp {ℓ : ℕ} {V : WeilSystem S F R}
    (hV : Weil.IsConstructible ℓ V.obj.a) :
    ∃ ι : (delaySystem S F R).obj V ⟶ V, (toDelaySystem S F R).app V ≫ ι = ℓ • 𝟙 V := by
  have h (m : ℕ) := epi_map_and_smul_eq_zero (fun m ↦ (hV m).2.2) m 1
  let τ := (toDelaySystem S F R).app V
  have hτ (m : ℕᵒᵖ) : Epi (((forgetSystem S F R).map τ).app m) := by
    obtain ⟨_ | m⟩ := m
    exacts [⟨fun _ _ _ ↦ (isZero_zero _).eq_of_src _ _⟩, (h m).1]
  have : Epi τ := (forgetSystem S F R).epi_of_epi_map (NatTrans.epi_of_epi_app _)
  have h₁ : kernel.ι τ ≫ (ℓ • 𝟙 _) = 0 := by
    rw [Preadditive.comp_nsmul, Category.comp_id]
    refine (forgetSystem S F R).map_injective (NatTrans.ext (funext fun m ↦ ?_))
    obtain ⟨_ | m⟩ := m
    · obtain ⟨h₀, -⟩ := (hV 0).2.2
      have := (h 0).1
      rw [pow_zero, one_smul, Category.id_comp] at h₀
      exact (IsZero.of_epi_eq_zero _ h₀).eq_of_tgt _ _
    · have := (h m).2 _ congr(((forgetSystem S F R).map $(kernel.condition τ)).app (op (m + 1)))
      rwa [pow_one] at this
  exact ⟨(ShortComplex.exact_kernel τ).desc _ h₁, (ShortComplex.exact_kernel τ).g_desc _ h₁⟩

/-- The series of the maps that come one step later each time converge. -/
theorem exists_sub_delaySystem_eq {V W : WeilSystem S F R} (α : V ⟶ (delaySystem S F R).obj V)
    (ι : (delaySystem S F R).obj W ⟶ W) (f : V ⟶ W) :
    ∃ g, g - α ≫ (delaySystem S F R).map g ≫ ι = f := by
  let Θ (g : V ⟶ W) := α ≫ (delaySystem S F R).map g ≫ ι
  let e (m : ℕ) (g : V ⟶ W) : V.obj.a.obj (op m) ⟶ W.obj.a.obj (op m) := g.hom.f.app (op m)
  have h₀ (g : V ⟶ W) : e 0 (Θ g) = 0 :=
    congr($((isZero_zero _).eq_of_tgt (α.hom.f.app (op 0)) 0) ≫ _).trans zero_comp
  have h₁ {g g' : V ⟶ W} {m : ℕ} (h : e m g = e m g') : e (m + 1) (Θ g) = e (m + 1) (Θ g') :=
    congr(α.hom.f.app (op (m + 1)) ≫ $h ≫ ι.hom.f.app (op (m + 1)))
  let s : ℕ → (V ⟶ W) := Nat.rec 0 fun _ g ↦ f + Θ g
  have hs (n m : ℕ) (h : m < n) : e m (s n) = e m (s (n + 1)) := by
    induction n generalizing m with
    | zero => contradiction
    | succ n ih =>
      obtain _ | m := m
      · exact congrArg (e 0 f + ·) ((h₀ _).trans (h₀ _).symm)
      · exact congrArg (e (m + 1) f + ·) (h₁ (ih m (Nat.lt_of_succ_lt_succ h)))
  let g : V ⟶ W := ObjectProperty.homMk
    { f := NatTrans.ofOpSequence (fun m ↦ e m (s (m + 1))) fun m ↦
        (congrArg (_ ≫ ·) (hs _ _ m.lt_succ_self)).trans ((s (m + 2)).hom.f.naturality _)
      h := NatTrans.ext (funext fun m ↦ congr(($((s (m.unop + 1)).hom.h)).app m)) }
  have hg (m : ℕ) : e m g = e m (f + Θ g) := by
    obtain _ | m := m
    · exact congrArg (e 0 f + ·) ((h₀ _).trans (h₀ _).symm)
    · exact congrArg (e (m + 1) f + ·) (h₁ (g := s (m + 1)) rfl)
  exact ⟨g, sub_eq_iff_eq_add.2 (ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext
    (NatTrans.ext (funext fun m ↦ hg m.unop))))⟩

end WebsterWilliamson
