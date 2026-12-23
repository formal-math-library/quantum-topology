import Canon.AlgebraicTopology.Spectrum.LEC
import Mathlib.CategoryTheory.Monad.Basic

noncomputable section

namespace ZeroUniverseSpectra

open CategoryTheory OnePoint CoordinateFree

/-- The zero inner-product space `ℝ⁰`. -/
abbrev R0 : Type := EuclideanSpace ℝ (Fin 0)

/-- `ℝ⁰` has one point. -/
scoped instance : Subsingleton R0 := ⟨fun _ _ => PiLp.ext fun i => i.elim0⟩

/-- The indexing set of `ℝ⁰` has one member, `0`. -/
scoped instance : Subsingleton (IndexingSet.univ : IndexingSet R0) :=
  ⟨fun V W => Subtype.ext ((Submodule.eq_bot_of_subsingleton : V.1 = ⊥).trans
    (Submodule.eq_bot_of_subsingleton : W.1 = ⊥).symm)⟩

/-- A sphere `S^{W-V}` over `ℝ⁰` is the two-point space `S⁰`, discrete. -/
scoped instance (V W : (IndexingSet.univ : IndexingSet R0)) :
    DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- The one-point compactification of a finite `T₁` space is discrete. -/
theorem discreteTopology_onePoint (S : Type) [TopologicalSpace S] [T1Space S] [Finite S] :
    DiscreteTopology (OnePoint S) := by
  have : Finite (OnePoint S) := inferInstanceAs (Finite (Option S))
  infer_instance

/-- `L[n] = J((ℝ⁰)ⁿ, ℝ⁰)` is a point. -/
scoped instance (n : ℕ) : Subsingleton (LinearIsometrySpace (PiLp 2 fun _ : Fin n => R0) R0) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => congrArg LinearIsometrySpace.mk
    (LinearIsometry.ext fun _ => Subsingleton.elim _ _)⟩

/-- The unique linear isometry `(ℝ⁰)ⁿ → ℝ⁰`, the one point of `L[n]` over `ℝ⁰`. -/
def zeroIsometry (n : ℕ) : LinearIsometrySpace (PiLp 2 fun _ : Fin n => R0) R0 :=
  ⟨⟨0, fun x => by
    rw [show x = 0 from PiLp.ext fun _ => Subsingleton.elim _ _, LinearMap.zero_apply, norm_zero,
      norm_zero]⟩⟩

/-- Over `ℝ⁰` every prespectrum is a spectrum: `î_{V,V} : X_V → Ω⁰X_V` is a homeomorphism. -/
theorem isSpectrum (X : Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet R0)) :
    Prespectrum.IsSpectrum X := fun V W h => by
  obtain rfl : V = W := Subsingleton.elim V W
  let e : X.space V ≃ₜ
      ContinuousMap.BasedMap (OnePoint.infty : OnePoint ↥(V.1 ⊓ V.1ᗮ)) (X.base V) :=
    { toFun := X.adjointStructureMap V V h
      invFun := fun φ => φ.1 ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)
      left_inv := fun x => X.structureMap_self V x
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => by
        induction a using OnePoint.rec with
        | infty => exact (X.structureMap_infty V V h _).trans φ.2.symm
        | coe a =>
          rw [Subsingleton.elim a 0]
          exact X.structureMap_self V _)
      continuous_toFun := (X.structureMap V V h).curry.continuous.subtype_mk _
      continuous_invFun := (continuous_eval_const _).comp continuous_subtype_val }
  exact e.isHomeomorph

/-- Maps of spectra over `ℝ⁰` agree once their levels agree pointwise. -/
theorem hom_ext {X Y : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet R0)} {f g : X ⟶ Y}
    (h : ∀ V x, f.hom.map V x = g.hom.map V x) : f = g :=
  ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext (h V)))

/-- The prespectrum of a discrete based set `(Z, z)` over `ℝ⁰`: `X_V = Z`, with structure maps
the identification `Z ∧ S⁰ = Z`. -/
abbrev discPre (Z : Type) [TopologicalSpace Z] [DiscreteTopology Z] (z : Z) :
    Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet R0) where
  space _ := Z
  base _ := z
  structureMap _ _ _ := ⟨fun p => p.2.elim z fun _ => p.1, continuous_of_discreteTopology⟩
  structureMap_base _ _ _ a := by induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

/-- The spectrum of a discrete based set `(Z, z)` over `ℝ⁰`. -/
abbrev discSpec (Z : Type) [TopologicalSpace Z] [DiscreteTopology Z] (z : Z) :
    Spectrum.{0, 0} (IndexingSet.univ : IndexingSet R0) :=
  ⟨discPre Z z, isSpectrum _⟩

/-- The smash `ℤ ∧ ℤ` of based sets: the pairs with both entries zero (the base point) or both
nonzero. -/
abbrev IntSmash : Type := {p : ℤ × ℤ // p.1 = 0 ↔ p.2 = 0}

/-- The point `a ∧ b` of `ℤ ∧ ℤ`: the base point when `a = 0` or `b = 0`, else `(a, b)`. -/
def smashMk (a b : ℤ) : IntSmash :=
  if h : a = 0 ∨ b = 0 then ⟨(0, 0), Iff.rfl⟩
  else ⟨(a, b), by simp only [not_or] at h; exact iff_of_false h.1 h.2⟩

/-- Every point of `ℤ ∧ ℤ` is `a ∧ b` of its own entries. -/
theorem smashMk_self (p : IntSmash) : smashMk p.1.1 p.1.2 = p := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  unfold smashMk
  split_ifs with h0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 :=
      h0.elim (fun ha => ⟨ha, hab.1 ha⟩) fun hb => ⟨hab.2 hb, hb⟩
    rfl
  · rfl

/-- `X ⊔ {1}`: the levels of `X` with a disjoint point `1` adjoined, which the structure maps fix
(off the point at infinity of the sphere). -/
def plusPre (X : Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet R0)) :
    Prespectrum.{0, 0} (IndexingSet.univ : IndexingSet R0) where
  space V := X.space V ⊕ PUnit.{1}
  base V := .inl (X.base V)
  structureMap V W h := ⟨fun p => p.2.elim (.inl (X.base W)) fun a =>
      p.1.elim (fun x => .inl (X.structureMap V W h (x, OnePoint.some a))) fun _ => .inr (),
    continuous_prod_of_discrete_right.2 fun o => by
      induction o using OnePoint.rec with
      | infty => exact continuous_const
      | coe a =>
        exact (continuous_inl.comp ((X.structureMap V W h).continuous.comp
          (continuous_id.prodMk continuous_const))).sumElim continuous_const⟩
  structureMap_base V W h a := by
    induction a using OnePoint.rec with
    | infty => rfl
    | coe a => exact congrArg Sum.inl (X.structureMap_base V W h _)
  structureMap_infty _ _ _ _ := rfl
  structureMap_self V x := by
    rcases x with x | _
    · exact congrArg Sum.inl (X.structureMap_self V x)
    · rfl
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := by
    rcases x with x | _
    · exact congrArg Sum.inl (X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b)
    · rfl

/-- The spectrum `X ⊔ {1}` over `ℝ⁰`. -/
def plusSpec (X : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet R0)) :
    Spectrum.{0, 0} (IndexingSet.univ : IndexingSet R0) :=
  ⟨plusPre X.obj, isSpectrum _⟩

/-- `f ⊔ 1 : X ⊔ {1} → Y ⊔ {1}`. -/
def plusMap {X Y : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet R0)} (f : X ⟶ Y) :
    plusSpec X ⟶ plusSpec Y :=
  ObjectProperty.homMk
    { map := fun V => ⟨Sum.map (f.hom.map V) id, (f.hom.map V).continuous.sumMap continuous_id⟩
      map_base := fun V => congrArg Sum.inl (f.hom.map_base V)
      map_structureMap := fun V W h p => by
        obtain ⟨x, o⟩ := p
        induction o using OnePoint.rec with
        | infty => exact congrArg Sum.inl (f.hom.map_base W)
        | coe a =>
          rcases x with x | _
          · exact congrArg Sum.inl (f.hom.map_structureMap V W h (x, OnePoint.some a))
          · rfl }

/-- The unit `X → X ⊔ {1}`. -/
def plusUnit (X : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet R0)) : X ⟶ plusSpec X :=
  ObjectProperty.homMk
    { map := fun V => ⟨Sum.inl, continuous_inl⟩
      map_base := fun _ => rfl
      map_structureMap := fun V W h p => by
        obtain ⟨x, o⟩ := p
        induction o using OnePoint.rec with
        | infty => exact congrArg Sum.inl (X.obj.structureMap_infty V W h x)
        | coe a => rfl }

/-- The multiplication `(X ⊔ {1}) ⊔ {1} → X ⊔ {1}`, identifying the two adjoined points. -/
def plusJoin (X : Spectrum.{0, 0} (IndexingSet.univ : IndexingSet R0)) :
    plusSpec (plusSpec X) ⟶ plusSpec X :=
  ObjectProperty.homMk
    { map := fun V => ⟨Sum.elim id fun _ => .inr (), continuous_id.sumElim continuous_const⟩
      map_base := fun _ => rfl
      map_structureMap := fun V W h p => by
        obtain ⟨x, o⟩ := p
        induction o using OnePoint.rec with
        | infty => rfl
        | coe a =>
          rcases x with (x | _) | _ <;> rfl }

/-- The monad `X ↦ X ⊔ {1}` on spectra over `ℝ⁰`: its algebras are spectra with a chosen point. -/
def plusMonad : CategoryTheory.Monad (Spectrum.{0, 0} (IndexingSet.univ : IndexingSet R0)) where
  obj := plusSpec
  map := plusMap
  map_id _ := hom_ext fun _ x => by rcases x with _ | _ <;> rfl
  map_comp _ _ := hom_ext fun _ x => by rcases x with _ | _ <;> rfl
  η := { app := plusUnit, naturality := fun _ _ _ => hom_ext fun _ _ => rfl }
  μ := { app := plusJoin
         naturality := fun _ _ _ => hom_ext fun _ x => by rcases x with (_ | _) | _ <;> rfl }
  assoc _ := hom_ext fun _ x => by rcases x with ((_ | _) | _) | _ <;> rfl
  left_unit _ := hom_ext fun _ x => by rcases x with _ | _ <;> rfl
  right_unit _ := hom_ext fun _ x => by rcases x with _ | _ <;> rfl

end ZeroUniverseSpectra
