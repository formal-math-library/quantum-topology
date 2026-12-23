import Canon.Lemmas.Links3.Proofs.Topology.StableEquivalence
import Canon.Other.Proofs.LinkHomology.Spectrum.MooreWedge
import Canon.Published3.StableHomotopy.MooreWedge

/-!
# Wedges of Moore spectra

In a proof of the library and officially a finite wedge of Moore spectra is a formal desuspension of
a wedge of suspended Moore spaces of cyclic groups. The Moore spaces, the suspensions and the wedges
are quotients by relations written in different ways.

## Main results

* `Published3.Links.MooreWedge.exists_homeomorph_mooreWedge`: the wedges are homeomorphic.
* `Published3.Links.MooreWedge.isWedgeOfMooreSpectra_iff`: the spectra of this kind agree.
-/

noncomputable section

open CategoryTheory Canon.LinkHomology

namespace Published3.Links.MooreWedge

open StableEquivalence (toFormalSuspension)

/-- A homeomorphism between quotient spaces. -/
def quotHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {r : X → X → Prop}
    {s : Y → Y → Prop} (e : X ≃ₜ Y) (h : ∀ a b, r a b → Quot.mk s (e a) = Quot.mk s (e b))
    (h' : ∀ a b, s a b → Quot.mk r (e.symm a) = Quot.mk r (e.symm b)) : Quot r ≃ₜ Quot s where
  toFun := Quot.lift (fun a => Quot.mk s (e a)) h
  invFun := Quot.lift (fun a => Quot.mk r (e.symm a)) h'
  left_inv := Quot.ind fun a => congrArg (Quot.mk r) (e.symm_apply_apply a)
  right_inv := Quot.ind fun a => congrArg (Quot.mk s) (e.apply_symm_apply a)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp e.continuous)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp e.symm.continuous)

/-- The two Moore spaces of a cyclic group. -/
def mooreSpaceHomeomorph (m : ℕ) : mooreSpace m ≃ₜ (cyclicMooreSpace m).right :=
  quotHomeomorph (s := (mooreSetoid m).r) (Homeomorph.refl _) (fun _ _ h => Quot.sound (.inr h))
    fun _ _ h => h.elim (congrArg (Quot.mk _)) fun h => Quot.sound h

/-- The iterated suspensions of homeomorphic based spaces are homeomorphic. -/
theorem exists_homeomorph_iteratedSuspension {X : Type} [TopologicalSpace X] {x₀ : X}
    {Z : PointedTopCat.{0}} (e : X ≃ₜ Z.right) (he : e x₀ = Z.pt) (N : ℕ) :
    ∃ f : IteratedSuspension N X x₀ ≃ₜ ((PointedTopCat.iteratedSuspension N).obj Z).right,
      f (IteratedSuspension.base N X x₀) = ((PointedTopCat.iteratedSuspension N).obj Z).pt := by
  obtain ⟨f, hf⟩ := StableEquivalence.exists_homeomorph_iteratedSuspension x₀ N
  let i : PointedTopCat.of X x₀ ≅ Z := Under.isoMk (TopCat.isoOfHomeo e) (by ext; exact he)
  let j := (PointedTopCat.iteratedSuspension N).mapIso i
  refine ⟨f.trans (TopCat.homeoOfIso ((Under.forget _).mapIso j)), ?_⟩
  exact (congrArg j.hom.right hf).trans (ConcreteCategory.congr_hom (Under.w j.hom) PUnit.unit)

/-- The wedges of homeomorphic based spaces are homeomorphic. -/
theorem exists_homeomorph_wedge {ι : Type} {X : ι → TopCat.{0}} {x₀ : ∀ a, X a}
    {Z : ι → PointedTopCat.{0}}
    (h : ∀ a, ∃ f : X a ≃ₜ (Z a).right, f (x₀ a) = (Z a).pt) :
    ∃ f : basedWedge X x₀ ≃ₜ (PointedTopCat.iWedge Z).right,
      f (basedWedgeBase X x₀) = (PointedTopCat.iWedge Z).pt := by
  choose f hf using h
  let e : (Σ a, X a) ≃ₜ Σ a, (Z a).right :=
    { Equiv.sigmaCongrRight fun a => (f a).toEquiv with
      continuous_toFun := continuous_sigma fun a => continuous_sigmaMk.comp (f a).continuous
      continuous_invFun := continuous_sigma fun a => continuous_sigmaMk.comp (f a).symm.continuous }
  refine ⟨quotHomeomorph ((Homeomorph.sumComm _ _).trans ((Homeomorph.refl _).sumCongr e)) ?_ ?_,
    rfl⟩
  · rintro _ _ ⟨a, rfl, rfl⟩
    exact (Quot.sound ⟨rfl, a, congrArg (fun z => Sum.inr (Sigma.mk a z)) (hf a)⟩).symm
  · rintro _ _ ⟨rfl, a, rfl⟩
    refine (Quot.sound ⟨a, congrArg (fun z => Sum.inl (Sigma.mk a z)) ?_, rfl⟩).symm
    exact (f a).symm_apply_eq.2 (hf a).symm

/-- **Agreement.** The wedges are homeomorphic as based spaces, with the same number of
desuspensions. -/
theorem exists_homeomorph_mooreWedge {s : ℕ} (m N : Fin s → ℕ) (d : ℤ) :
    (Published3.mooreWedge m N d).degree = -(Canon.LinkHomology.mooreWedge m N d).shift ∧
      ∃ f : (Canon.LinkHomology.mooreWedge m N d).space ≃ₜ
          (Published3.mooreWedge m N d).space.right,
        f (Canon.LinkHomology.mooreWedge m N d).base = (Published3.mooreWedge m N d).space.pt :=
  ⟨rfl, exists_homeomorph_wedge fun a =>
    exists_homeomorph_iteratedSuspension (mooreSpaceHomeomorph (m a)) rfl (N a)⟩

/-- **Agreement.** A formal desuspension is a wedge of Moore spectra exactly when the official
formal suspension is one. -/
theorem isWedgeOfMooreSpectra_iff (P : DesuspendedSpace) :
    Canon.LinkHomology.IsWedgeOfMooreSpectra P ↔
      Published3.IsWedgeOfMooreSpectra (toFormalSuspension P) := by
  have key : ∀ {s : ℕ} (m N : Fin s → ℕ) (d : ℤ),
      (toFormalSuspension (Canon.LinkHomology.mooreWedge m N d)).StablyEquivalent
        (Published3.mooreWedge m N d) := fun m N d => by
    obtain ⟨hd, f, hf⟩ := exists_homeomorph_mooreWedge m N d
    exact Topology.FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv hd.symm
      (StableEquivalence.areBasedHomotopyEquivalent_iff.1
        (AreBasedHomotopyEquivalent.of_homeomorph f hf))
  refine exists_congr fun s => exists_congr fun m => exists_congr fun N => exists_congr fun d => ?_
  rw [StableEquivalence.areStablyEquivalent_iff]
  exact ⟨fun h => h.trans (key m N d), fun h => h.trans (key m N d).symm⟩

end Published3.Links.MooreWedge
