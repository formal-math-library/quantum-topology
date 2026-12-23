import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.LanglandsStatement.Whittaker.CoproductPushout
import Canon.Lemmas.MainEquivalence.AffineMaps.ComponentPushouts
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Properties on `π₀` of the base changes of an affine map

Let `P` be a property of ring maps that is stable under composition and base change.  A map of
affines over animated algebras with `P` on `π₀` has `P` on `π₀` of all its base changes, as `π₀` of
a base change is a base change.  If `P` descends along faithfully flat maps then it may be checked
for an affine map after a covering of each point of the target that is faithfully flat on `π₀`.

## Main results

* `DerivedGeometry.IsAffineMorphismWith.inter`: base changes in two sets of maps.
* `DerivedGeometry.isAffineMorphismWith_piZeroMap_of_isStronglyInitial`: maps of affines.
* `DerivedGeometry.isAffineMorphismWith_piZeroMap_of_locally`: descent.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

variable {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}

namespace CommAlgCat

variable {k : Type u} [CommRing k] {A B C D : CommAlgCat.{u} k} {f : A ⟶ B} {g : A ⟶ C}
  {i : B ⟶ D} {j : C ⟶ D}

/-- A property of ring maps stable under base change passes along pushouts of algebras. -/
theorem map_of_isPushout (hP : RingHom.IsStableUnderBaseChange P) (h : IsPushout f g i j)
    (hg : P g.hom.toRingHom) : P i.hom.toRingHom := by
  let _ : Algebra A B := f.hom.toRingHom.toAlgebra
  let _ : Algebra A C := g.hom.toRingHom.toAlgebra
  let _ : Algebra B D := i.hom.toRingHom.toAlgebra
  let _ : Algebra C D := j.hom.toRingHom.toAlgebra
  let _ : Algebra A D := (f ≫ i).hom.toRingHom.toAlgebra
  have : IsScalarTower A B D := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A C D := .of_algebraMap_eq fun a => congr(CommAlgCat.Hom.hom $(h.w) a)
  have := (algebraIsPushout_of_isPushout h rfl rfl rfl rfl).symm
  exact hP A C B D hg

/-- A property of ring maps that descends along faithfully flat maps does so in pushouts of
algebras. -/
theorem of_map_isPushout (hP : RingHom.CodescendsAlong P RingHom.FaithfullyFlat)
    (h : IsPushout f g i j) (hf : f.hom.toRingHom.FaithfullyFlat) (hi : P i.hom.toRingHom) :
    P g.hom.toRingHom := by
  let _ : Algebra A B := f.hom.toRingHom.toAlgebra
  let _ : Algebra A C := g.hom.toRingHom.toAlgebra
  let _ : Algebra B D := i.hom.toRingHom.toAlgebra
  let _ : Algebra C D := j.hom.toRingHom.toAlgebra
  let _ : Algebra A D := (f ≫ i).hom.toRingHom.toAlgebra
  have : IsScalarTower A B D := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A C D := .of_algebraMap_eq fun a => congr(CommAlgCat.Hom.hom $(h.w) a)
  have := (algebraIsPushout_of_isPushout h rfl rfl rfl rfl).symm
  exact hP (R := A) (S := C) (R' := B) (S' := D) hf hi

end CommAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Maps of animated algebras with a property on `π₀` compose. -/
theorem piZeroMap_δ_one (hP : RingHom.RespectsIso P) (hc : RingHom.StableUnderComposition P)
    (t : (animatedAlgebras k) _⦋2⦌)
    (h₂ : P (animatedAlgebras.piZeroMap ((animatedAlgebras k).δ 2 t)))
    (h₀ : P (animatedAlgebras.piZeroMap ((animatedAlgebras k).δ 0 t))) :
    P (animatedAlgebras.piZeroMap ((animatedAlgebras k).δ 1 t)) := by
  have h₁ := (animatedAlgebras.piZeroMap_map_iff (SimplexCategory.δ 2).op t hP (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (Fin.zero_le _) (i' := (0 : Fin 3)) (j' := (1 : Fin 3)) rfl rfl
    (Fin.zero_le _)).1 h₂
  have h₃ := (animatedAlgebras.piZeroMap_map_iff (SimplexCategory.δ 0).op t hP (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (Fin.zero_le _) (i' := (1 : Fin 3)) (j' := (2 : Fin 3)) rfl rfl
    (Fin.le_last _)).1 h₀
  refine (animatedAlgebras.piZeroMap_map_iff (SimplexCategory.δ 1).op t hP (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (Fin.zero_le _) (i' := (0 : Fin 3)) (j' := (2 : Fin 3)) rfl rfl
    (Fin.zero_le _)).2 ?_
  have hcomp := (animatedAlgebras.piZeroChain t).map_comp (homOfLE (Fin.zero_le (1 : Fin 3)))
    (homOfLE (Fin.le_last (1 : Fin 3)))
  exact (congrArg (fun t => P t.hom.toRingHom) hcomp).mpr (hc _ _ h₁ h₃)

/-- Invertible maps of animated algebras have every property on `π₀` that identities have. -/
theorem piZeroMap_of_isInvertibleEdge (hP : RingHom.RespectsIso P)
    (hi : RingHom.ContainsIdentities P) {x y : (animatedAlgebras k) _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge e) : P (animatedAlgebras.piZeroMap e.edge) := by
  have : IsIso ((animatedAlgebras.piZeroChain (e.edge : (animatedAlgebras k).obj (op ⦋1⦌))).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))) :=
    isIso_map'_of_isInvertibleEdge (e.map (animatedAlgebras.piZero k)) (he.map _)
  exact hP.1 _ (CommAlgCat.algEquivOfIso (asIso
    ((animatedAlgebras.piZeroChain (e.edge : (animatedAlgebras k).obj (op ⦋1⦌))).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))))).toRingEquiv (hi _)

section Intersections

variable {B T X Y : SSet.{u}} [Quasicategory B] {q : Y ⟶ B} {S S' : Set (B _⦋1⦌)}
  (hcomp : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S → B.δ 0 t ∈ S → B.δ 1 t ∈ S)
  (hinv : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S)

include hcomp hinv

/-- **The base changes of an affine map with base changes in `S`** lie in `S`, whatever initial
vertices one takes. -/
theorem IsAffineMorphismWith.mem (hq : leftFibrations q) [Quasicategory X] {f : X ⟶ Y}
    (hf : IsAffineMorphismWith q S f) {π : T ⟶ Y} (hπ : leftFibrations π) {s : T _⦋0⦌}
    (hs : IsStronglyInitial s) {v : (pullback π f : SSet.{u}) _⦋0⦌} (hv : IsStronglyInitial v)
    (e : Edge s ((pullback.fst π f).app _ v)) : q.app _ (π.app _ e.edge) ∈ S := by
  have : Quasicategory Y := quasicategory_of_leftFibrations hq
  have : Quasicategory T := quasicategory_of_leftFibrations hπ
  obtain ⟨w, e₀, hw, he₀⟩ := hf.exists_edge_pullback hcomp hinv hq hπ hs
  obtain ⟨μ⟩ := hw.nonempty_edge v
  have hμ := (hw.isInvertibleEdge hv μ).map (pullback.fst π f ≫ π ≫ q)
  obtain ⟨t⟩ := hs.nonempty_compStruct e₀ (μ.map (pullback.fst π f)) e
  have h := hcomp ((t.map π).map q).simplex (by rw [((t.map π).map q).d₂]; exact he₀)
    (by rw [((t.map π).map q).d₀]; exact hinv _ hμ)
  rwa [((t.map π).map q).d₁] at h

/-- **Base changes in two sets of maps.** -/
theorem IsAffineMorphismWith.inter
    (hcomp' : ∀ t : B _⦋2⦌, B.δ 2 t ∈ S' → B.δ 0 t ∈ S' → B.δ 1 t ∈ S')
    (hinv' : ∀ {a b : B _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → e.edge ∈ S')
    (hq : leftFibrations q) [Quasicategory X] {f : X ⟶ Y} (h : IsAffineMorphismWith q S f)
    (h' : IsAffineMorphismWith q S' f) : IsAffineMorphismWith q (S ∩ S') f := by
  have : Quasicategory Y := quasicategory_of_leftFibrations hq
  refine isAffineMorphismWith_of_forall (S := S ∩ S')
    (fun t h₂ h₀ => ⟨hcomp t h₂.1 h₀.1, hcomp' t h₂.2 h₀.2⟩)
    (fun e he => ⟨hinv e he, hinv' e he⟩) hq h.leftFibrations_source fun y => ?_
  have hτ := altSlice.leftFibrations_forget (SSet.const y : Δ[0] ⟶ Y)
  have hs := HomInitial.isStronglyInitial_identity y
  obtain ⟨v, e, hv, he⟩ := h.exists_edge_pullback hcomp hinv hq hτ hs
  exact ⟨_, _, sliceIdentity y, v, e, hτ, hs, SSet.yonedaEquiv_const y, hv, he,
    h'.mem hcomp' hinv' hq hτ hs hv e⟩

end Intersections

section Descent

variable (hP : RingHom.RespectsIso P) (hc : RingHom.StableUnderComposition P)
  (hi : RingHom.ContainsIdentities P) {X Y : SSet.{u + 1}} {q : Y ⟶ animatedAlgebras k}
  (hq : leftFibrations q) {f : X ⟶ Y} (hf : leftFibrations f) (hfa : IsAffineMorphism f)

include hP hc hi hq hf hfa

/-- **A map of affines with a property on `π₀`** has it on all base changes. -/
theorem isAffineMorphismWith_piZeroMap_of_isStronglyInitial (hb : RingHom.IsStableUnderBaseChange P)
    {y : Y _⦋0⦌} (hy : IsStronglyInitial y) {x : X _⦋0⦌} (hx : IsStronglyInitial x)
    (α : Edge y (f.app _ x)) (hα : P (animatedAlgebras.piZeroMap (q.app _ α.edge))) :
    IsAffineMorphismWith q {e | P (animatedAlgebras.piZeroMap e)} f := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y := quasicategory_of_leftFibrations hq
  have : Quasicategory X := quasicategory_of_leftFibrations hf
  refine isAffineMorphismWith_of_forall (S := {e | P (animatedAlgebras.piZeroMap e)})
    (fun t h₂ h₀ => piZeroMap_δ_one hP hc t h₂ h₀)
    (fun e he => piZeroMap_of_isInvertibleEdge hP hi e he) hq
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hf hq) fun z => ?_
  let τ := altSlice.forget (SSet.const z : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have hs := HomInitial.isStronglyInitial_identity z
  obtain ⟨v, hv⟩ := hfa.exists_isStronglyInitial_pullback hτ hs
  obtain ⟨i⟩ := hs.nonempty_edge ((pullback.fst τ f).app _ v)
  obtain ⟨j⟩ := hx.nonempty_edge ((pullback.snd τ f).app _ v)
  obtain ⟨β⟩ := hy.nonempty_edge (τ.app _ (sliceIdentity z))
  refine ⟨_, τ, sliceIdentity z, v, i, hτ, hs, SSet.yonedaEquiv_const z, hv, ?_⟩
  exact (animatedAlgebras.homEquiv_map_piZero_iff hP ((i.map τ).map q)).1
    (CommAlgCat.map_of_isPushout hb (isPushout_pointMap hq hy hτ hf hs hx hv β α i j)
      ((animatedAlgebras.homEquiv_map_piZero_iff hP (α.map q)).2 hα))

/-- **A property on `π₀` of the base changes of an affine map** may be checked after a map that is
faithfully flat on `π₀` of each point of the target. -/
theorem isAffineMorphismWith_piZeroMap_of_locally
    (hd : RingHom.CodescendsAlong P RingHom.FaithfullyFlat)
    (hloc : ∀ y : Y _⦋0⦌, ∃ (y' : Y _⦋0⦌) (e : Edge y y'),
      (animatedAlgebras.piZeroMap (q.app _ e.edge)).FaithfullyFlat ∧
      ∃ (T : SSet.{u + 1}) (π : T ⟶ Y), leftFibrations π ∧ (∃ t : T _⦋0⦌, π.app _ t = y') ∧
        IsAffineMorphismWith (π ≫ q) {e | P (animatedAlgebras.piZeroMap e)} (pullback.fst π f)) :
    IsAffineMorphismWith q {e | P (animatedAlgebras.piZeroMap e)} f := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y := quasicategory_of_leftFibrations hq
  have : Quasicategory X := quasicategory_of_leftFibrations hf
  have h₂ (t : (animatedAlgebras k) _⦋2⦌) := piZeroMap_δ_one hP hc t
  have h₀ {a b : (animatedAlgebras k) _⦋0⦌} (e : Edge a b) (he : IsInvertibleEdge e) :=
    piZeroMap_of_isInvertibleEdge hP hi e he
  refine isAffineMorphismWith_of_forall (S := {e | P (animatedAlgebras.piZeroMap e)}) h₂ h₀ hq
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hf hq) fun y => ?_
  obtain ⟨y', e, he, T, π, hπ, ⟨t, rfl⟩, ha⟩ := hloc y
  let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ Y)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  have : Quasicategory (altSlice (SSet.const y : Δ[0] ⟶ Y)) := quasicategory_of_leftFibrations hτ
  have hl := HomInitial.isStronglyInitial_identity y
  obtain ⟨c, hc⟩ := hfa.exists_isStronglyInitial_pullback hτ hl
  obtain ⟨d⟩ := hl.nonempty_edge ((pullback.fst τ f).app _ c)
  refine ⟨_, τ, sliceIdentity y, c, d, hτ, hl, SSet.yonedaEquiv_const y, hc, ?_⟩
  -- lift the covering to the slice
  obtain ⟨b, e', hb, he'⟩ := SSet.leftFibrations.exists_edge_lift (q := τ) hτ (sliceIdentity y)
    (e.ofEq (SSet.yonedaEquiv_const y).symm rfl)
  let σ := altSlice.forget (SSet.const b : Δ[0] ⟶ altSlice (SSet.const y : Δ[0] ⟶ Y))
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hu := HomInitial.isStronglyInitial_identity b
  have hub : σ.app _ (sliceIdentity b) = b := SSet.yonedaEquiv_const b
  have hστ : leftFibrations (σ ≫ τ) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hτ
  have hστb : (σ ≫ τ).app _ (sliceIdentity b) = π.app _ t := (congrArg (τ.app _) hub).trans hb
  -- the base change over the point of `T`
  have hπq : leftFibrations (π ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hπ hq
  have : Quasicategory T := quasicategory_of_leftFibrations hπ
  have : Quasicategory (pullback π f) := quasicategory_of_leftFibrations
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) π f hf)
  let ρ := altSlice.forget (SSet.const t : Δ[0] ⟶ T)
  have hρ : leftFibrations ρ := altSlice.leftFibrations_forget _
  have hs := HomInitial.isStronglyInitial_identity t
  obtain ⟨v, i, hv, hiv⟩ := ha.exists_edge_pullback (S := {e | P (animatedAlgebras.piZeroMap e)})
    h₂ h₀ hπq hρ hs
  -- moved to the slice under the lift
  obtain ⟨g, hg, hgs⟩ := leftFibrations.exists_map_of_isStronglyInitial hστ (ρ ≫ π) hs
    (sliceIdentity b) (hστb.trans (congrArg (π.app _) (SSet.yonedaEquiv_const t).symm))
  let n := (pullbackRightPullbackFstIso π f ρ).hom
  have hn : n ≫ pullback.fst (ρ ≫ π) f = pullback.fst ρ (pullback.fst π f) :=
    pullbackRightPullbackFstIso_hom_fst π f ρ
  let m : pullback (ρ ≫ π) f ⟶ pullback (σ ≫ τ) f :=
    pullback.lift (pullback.fst (ρ ≫ π) f ≫ g) (pullback.snd (ρ ≫ π) f)
      (by rw [Category.assoc, hg, pullback.condition])
  have hρπ : leftFibrations (ρ ≫ π) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hρ hπ
  have hm : IsStronglyInitial (m.app _ (n.app _ v)) :=
    isStronglyInitial_pullbackMap hρπ hστ hg hs (hgs.symm ▸ hu)
      ((isStronglyInitial_app_iff_of_isIso n _).2 hv)
  let r := (pullbackRightPullbackFstIso τ f σ).inv
  have hr : r ≫ pullback.fst σ (pullback.fst τ f) = pullback.fst (σ ≫ τ) f :=
    pullbackRightPullbackFstIso_inv_fst τ f σ
  have hfst : (pullback.fst σ (pullback.fst τ f)).app _ (r.app _ (m.app _ (n.app _ v))) =
      g.app _ ((pullback.fst ρ (pullback.fst π f)).app _ v) := by
    change ((n ≫ m ≫ r) ≫ pullback.fst σ (pullback.fst τ f)).app _ v = _
    rw [Category.assoc, Category.assoc, hr, pullback.lift_fst, ← Category.assoc, hn]
    rfl
  have hw : IsStronglyInitial (r.app _ (m.app _ (n.app _ v))) :=
    (isStronglyInitial_app_iff_of_isIso r _).2 hm
  obtain ⟨j⟩ := hc.nonempty_edge
    ((pullback.snd σ (pullback.fst τ f)).app _ (r.app _ (m.app _ (n.app _ v))))
  have hsq := isPushout_pointMap (r := τ ≫ q)
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hτ hq) hl hσ
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) τ f hf) hu hc hw
    (e'.ofEq rfl hub.symm) d ((i.map g).ofEq hgs hfst.symm) j
  refine (animatedAlgebras.homEquiv_map_piZero_iff hP (d.map (τ ≫ q))).1
    (CommAlgCat.of_map_isPushout hd hsq ?_ ?_)
  · refine (animatedAlgebras.homEquiv_map_piZero_iff (P := fun f => f.FaithfullyFlat)
      RingHom.FaithfullyFlat.respectsIso ((e'.ofEq rfl hub.symm).map (τ ≫ q))).2 ?_
    exact (congrArg (fun z => (animatedAlgebras.piZeroMap (q.app _ z)).FaithfullyFlat)
      he').mpr he
  · refine (animatedAlgebras.homEquiv_map_piZero_iff hP
      ((((i.map g).ofEq hgs hfst.symm).map σ).map (τ ≫ q))).2 ?_
    exact (congrArg (fun φ : altSlice (SSet.const t : Δ[0] ⟶ T) ⟶ Y =>
      P (animatedAlgebras.piZeroMap (q.app _ (φ.app _ i.edge)))) hg).mpr hiv

end Descent

end DerivedGeometry

end
