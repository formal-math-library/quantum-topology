import Canon.Lemmas.StableHomotopy.EquivariantPreadditive
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive
import Canon.Lemmas.StableHomotopy.Roofs
import Canon.Lemmas.StableHomotopy.SignLoopFunctor
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.GroupTheory.OrderOfElement

/-!
# Torsion classes of equivariant maps

The functors induced on the homotopy categories by `X ↦ Ω^σ X` and by forgetting the action
preserve products, so they are additive. A spectrum whose homotopy groups are uniquely divisible
receives no non-zero class of maps of finite order.

## Main definitions

* `GSpectrum.hoSignLoop`, `GSpectrum.hoForget`: the two functors on the homotopy categories.

## Main statements

* `GSpectrum.eq_zero_of_isOfFinAddOrder`: a class of finite order into a spectrum with uniquely
  divisible homotopy groups is zero.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace GSpectrum

/-- The functor induced on the homotopy categories by `X ↦ Ω^σ X`. -/
def hoSignLoop : SequentialSpectrum.HomotopyCategory.{0} ⥤ BorelHomotopyCategory.{0} ℤˣ :=
  Localization.Construction.lift
    (signLoopFunctor ⋙ (borelWeakEquivalences.{0} ℤˣ).Q) fun _ _ f hf =>
      (borelWeakEquivalences ℤˣ).Q_inverts (signLoopFunctor.map f)
        ((SequentialSpectrum.weakEquivalences_loopMap_iff f).2 hf)

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The functor that forgets the action, on the homotopy categories. -/
def hoForget : BorelHomotopyCategory.{u} G ⥤ SequentialSpectrum.HomotopyCategory.{u} :=
  Localization.Construction.lift (forget G ⋙ SequentialSpectrum.toHomotopyCategory) fun _ _ f hf =>
    SequentialSpectrum.weakEquivalences.Q_inverts f.hom hf

variable [LocallyCompactSpace G]

/-- Forgetting the action preserves the zero morphisms. -/
instance : (hoForget (G := G)).PreservesZeroMorphisms where
  map_zero A B := by
    exact (congrArg (fun φ => hoForget.map (X := A) (Y := B) φ)
      ((toBorelHomotopyCategory G).map_zero A.as.obj B.as.obj).symm).trans
        (SequentialSpectrum.toHomotopyCategory.map_zero _ _)

/-- Forgetting the action is additive. -/
instance : (hoForget (G := G)).Additive := by
  have : ∀ K : Discrete WalkingPair ⥤ BorelHomotopyCategory.{u} G, PreservesLimit K hoForget := by
    intro K
    have : PreservesLimit (pair (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)) (hoForget (G := G)) :=
      preservesLimit_of_preserves_limit_cone
        (prodIsLimitHo (K.obj ⟨.left⟩).as.obj (K.obj ⟨.right⟩).as.obj)
        ((isLimitMapConeBinaryFanEquiv hoForget _ _).symm (SequentialSpectrum.prodIsLimitHo _ _))
    exact preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm
  have : PreservesLimitsOfShape (Discrete WalkingPair) (hoForget (G := G)) := ⟨fun {K} => this K⟩
  exact Functor.additive_of_preserves_binary_products _

/-- The product of two spectra of maps out of `S^σ` is that of the product. -/
def signLoopProdIso (X Y : SequentialSpectrum.{0}) :
    signLoopFunctor.obj (SequentialSpectrum.prod X Y) ≅
      prod (signLoopFunctor.obj X) (signLoopFunctor.obj Y) where
  hom := prodLift (signLoopFunctor.map (SequentialSpectrum.prodFst X Y))
    (signLoopFunctor.map (SequentialSpectrum.prodSnd X Y))
  inv := Hom.mk (X := prod (signLoopFunctor.obj X) (signLoopFunctor.obj Y))
    (Y := signLoopFunctor.obj (SequentialSpectrum.prod X Y))
    { app := fun n => ⟨fun p : Path (X.base n) (X.base n) × Path (Y.base n) (Y.base n) =>
          p.1.prod p.2,
        Path.continuous_uncurry_iff.1 (show Continuous
          fun q : (Path (X.base n) (X.base n) × Path (Y.base n) (Y.base n)) × unitInterval =>
            (q.1.1 q.2, q.1.2 q.2) from
          (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
            (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
      app_base := fun _ => Path.ext rfl
      app_structMap := fun _ _ _ => Path.ext rfl }
    fun _ _ _ => Path.ext rfl
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Maps out of `S^σ` preserve the zero morphisms. -/
instance : hoSignLoop.PreservesZeroMorphisms where
  map_zero A B := by
    have h : signLoopFunctor.map (0 : A.as.obj ⟶ B.as.obj) = 0 :=
      hom_ext (SequentialSpectrum.hom_ext fun _ _ => Path.ext rfl)
    exact (congrArg (fun φ => hoSignLoop.map (X := A) (Y := B) φ)
      (SequentialSpectrum.toHomotopyCategory.map_zero A.as.obj B.as.obj).symm).trans
        ((congrArg (toBorelHomotopyCategory ℤˣ).map h).trans
          ((toBorelHomotopyCategory ℤˣ).map_zero _ _))

/-- Maps out of `S^σ` form an additive functor of the homotopy categories. -/
instance : hoSignLoop.Additive := by
  have : ∀ K : Discrete WalkingPair ⥤ SequentialSpectrum.HomotopyCategory.{0},
      PreservesLimit K hoSignLoop := by
    intro K
    let X := (K.obj ⟨.left⟩).as.obj
    let Y := (K.obj ⟨.right⟩).as.obj
    have hlim : IsLimit (BinaryFan.mk
        ((toBorelHomotopyCategory ℤˣ).map (signLoopFunctor.map (SequentialSpectrum.prodFst X Y)))
        ((toBorelHomotopyCategory ℤˣ).map
          (signLoopFunctor.map (SequentialSpectrum.prodSnd X Y)))) :=
      (prodIsLimitHo (signLoopFunctor.obj X) (signLoopFunctor.obj Y)).ofIsoLimit
        (BinaryFan.ext ((toBorelHomotopyCategory ℤˣ).mapIso (signLoopProdIso X Y)).symm
          ((toBorelHomotopyCategory ℤˣ).map_comp (signLoopProdIso X Y).inv
            (signLoopFunctor.map (SequentialSpectrum.prodFst X Y)))
          ((toBorelHomotopyCategory ℤˣ).map_comp (signLoopProdIso X Y).inv
            (signLoopFunctor.map (SequentialSpectrum.prodSnd X Y))))
    have : PreservesLimit (pair (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)) hoSignLoop :=
      preservesLimit_of_preserves_limit_cone (SequentialSpectrum.prodIsLimitHo X Y)
        ((isLimitMapConeBinaryFanEquiv hoSignLoop _ _).symm hlim)
    exact preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm
  have : PreservesLimitsOfShape (Discrete WalkingPair) hoSignLoop := ⟨fun {K} => this K⟩
  exact Functor.additive_of_preserves_binary_products _

end GSpectrum

namespace SequentialSpectrum

/-- On homotopy groups a multiple of a morphism of `ho S` is the power. -/
theorem hoHomotopyGroupCommGrp_map_nsmul {A B : HomotopyCategory.{u}} (k : ℕ) (n : ℤ) (f : A ⟶ B)
    (x : (hoHomotopyGroupCommGrp n).obj A) :
    ((hoHomotopyGroupCommGrp n).map (k • f)).hom x =
      ((hoHomotopyGroupCommGrp n).map f).hom x ^ k := by
  induction k with
  | zero => rw [zero_smul, hoHomotopyGroupCommGrp_map_zero, pow_zero]
  | succ k ih => rw [succ_nsmul, hoHomotopyGroupCommGrp_map_add, ih, pow_succ]

end SequentialSpectrum

namespace GSpectrum

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

/-- A class of finite order into a spectrum with uniquely divisible homotopy groups is zero. -/
theorem eq_zero_of_isOfFinAddOrder {A : BorelHomotopyCategory.{u} G} {C : GSpectrum.{u} G}
    (hC : ∀ k : ℕ, 0 < k → ∀ n : ℤ,
      Function.Bijective fun z : C.toSequentialSpectrum.homotopyGroup n => z ^ k)
    {f : A ⟶ (toBorelHomotopyCategory G).obj C} (hf : IsOfFinAddOrder f) : f = 0 := by
  obtain ⟨k, hk, hkf⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hf
  suffices IsIso (k • 𝟙 ((toBorelHomotopyCategory G).obj C)) by
    rw [← cancel_mono (k • 𝟙 ((toBorelHomotopyCategory G).obj C)), zero_comp,
        Preadditive.comp_nsmul,
      Category.comp_id, hkf]
  obtain ⟨ρ, hρ⟩ := Roof.exists_toHom_eq (k • 𝟙 ((toBorelHomotopyCategory G).obj C))
  have e : (toBorelHomotopyCategory G).map ρ.back ≫ ρ.toHom =
      (toBorelHomotopyCategory G).map ρ.fwd := by
    exact (Localization.Construction.wIso ρ.back ρ.back_mem).hom_inv_id_assoc _
  have hfwd : borelWeakEquivalences G ρ.fwd := by
    intro n
    rw [hρ, Preadditive.comp_nsmul, Category.comp_id] at e
    have key : ⇑(SequentialSpectrum.Hom.homotopyGroupMap ρ.fwd.hom n) =
        (fun z => z ^ k) ∘ SequentialSpectrum.Hom.homotopyGroupMap ρ.back.hom n := by
      funext x
      have h : k • SequentialSpectrum.toHomotopyCategory.map ρ.back.hom =
          SequentialSpectrum.toHomotopyCategory.map ρ.fwd.hom :=
        (Functor.map_nsmul hoForget).symm.trans (congrArg (fun v => hoForget.map v) e)
      exact ((congrArg (fun v : SequentialSpectrum.HomotopyClasses ρ.apex.toSequentialSpectrum
          C.toSequentialSpectrum => ((SequentialSpectrum.hoHomotopyGroupCommGrp n).map v).hom x)
        h).symm).trans (SequentialSpectrum.hoHomotopyGroupCommGrp_map_nsmul
          (A := SequentialSpectrum.toHomotopyCategory.obj ρ.apex.toSequentialSpectrum)
          (B := SequentialSpectrum.toHomotopyCategory.obj C.toSequentialSpectrum) k n _ x)
    exact (congrArg Function.Bijective key).mpr ((hC k hk n).comp (ρ.back_mem n))
  have := (borelWeakEquivalences G).Q_inverts ρ.fwd hfwd
  have := (borelWeakEquivalences G).Q_inverts ρ.back ρ.back_mem
  rw [← hρ, Roof.toHom]
  infer_instance

end GSpectrum
