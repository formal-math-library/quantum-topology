/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Moduli
import Canon.Lemmas.QuantumRep.SemistableSections.FlatWords
import Canon.Lemmas.QuantumRep.SemistableSections.NonzeroVacua
import Canon.Lemmas.QuantumRep.SemistableSections.PointedDisc
import Canon.Lemmas.QuantumRep.SemistableSections.SpecialLinearCell
import Canon.Lemmas.QuantumRep.SemistableSections.VacuumModules
import Canon.Lemmas.QuantumRep.SemistableSections.VacuumWords
import Canon.Lemmas.FurtherProofs.BasicBundle.Existence
import Canon.Lemmas.FurtherProofs.CompactFactors.BigCell
import Canon.Lemmas.FurtherProofs.UnitaryBundles.SpecialLinear

/-!
# The vacua of the half-plane as sections over the stack of bundles

On a curve that is covered by the upper half-plane the determinant line bundle lives on the stack of
all bundles with trivial determinant.  The sections of its powers are the vacua of the half-plane,
and a section is zero at a flat unitary bundle exactly if its vacuum is zero at the vector of a word
that glues the bundle.

## Main results

* `UnitaryBundles.Cover.IsFlatAt.value_eq_zero_iff`: the zeros of a vacuum at flat bundles.
* `UnitaryBundles.exists_isDeterminantRoot_vacuaFibre`: the vacua as sections.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands CurveField.Complex FlatConnection
open FurtherTheory.Faithful HopfAlgebra LaszloLoops LaszloRoute LieAlgebra.AffineLaurent
open QuantumRep.SUn FurtherProofs.LaszloSection StackVerlinde.Bridge
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open scoped MatrixGroups TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UnitaryBundles

variable {g N : ℕ} [NeZero N] {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **The zeros of a vacuum** at a flat bundle: at the word that glues the bundle on the curve, and
at the one that glues it on the half-plane. -/
theorem Cover.IsFlatAt.value_eq_zero_iff {ι Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    {D : CellDatum ℂ (SpecialLinearFunctions ℂ N) ι Y Z}
    {idx : ι → {p : Fin N × Fin N // p.1 ≠ p.2}}
    (hx : ∀ {S : Type} [CommRing S] [Algebra ℂ S] (a : ι) (c : S),
      SpecialLinearFunctions.pointMatrix (BialgEquiv.refl ℂ _) (D.x a c) =
        Matrix.transvection (idx a).1.1 (idx a).1.2 c)
    {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ N))}
    {hκ : κ.lieInvariant _} {hκs : κ.IsSymm} {K : ℕ} {V : D.VacuumModule hκ hκs K}
    {C : TwoChartCurve ℂ} (E : C.Disc) {σ : LaurentSeries ℂ → LaurentSeries ℂ}
    {L : C.A → LaurentSeries ℂ} (hLE : ∀ a, σ (L a) = E.exp a) (hN : 2 ≤ N) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {U : Cover (mirrorHom h) C} {d : ℕ} (hU : U.IsPointed d)
    (hL : ∀ a (f : ℂ → ℂ), (∀ z, U.v z a = f z.1) →
      (L a).IsExpansionAtZero fun s => f (Complex.I + s))
    {G : vacuumModule hN K ≃ₗ[ℂ] V.V}
    (hG : ∀ f a u, G ((vacuumRep hN K).toLieHom (loop _ _
        (f ⊗ₜ LieAlgebra.SpecialLinear.single (idx a).1.1 (idx a).1.2 (idx a).2 (1 : ℂ))) u) =
      V.ρ.toLieHom (loop hκ hκs (σ f ⊗ₜ D.rootVector a)) (G u))
    (hv : G (CFT.slHighestVector hN (vacuumWeight hN K)) = V.v₀)
    {φ : Module.Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K (mirrorMarking h))
    {ρ : Rep g N} {T : TwoChartTorsor (SpecialLinearFunctions ℂ N) C ℂ}
    (hT : U.IsFlatAt (unitaryPoint N) (surfaceHom ρ) T (AlgHom.id ℂ ℂ))
    {W : List (ι × ℂ ⊗[ℂ] C.A)} (hW : T.IsGluedBy (D.word W)) {w : List (RootFactor N)}
    (hw : Glues h ρ w) :
    V.value E (φ ∘ₗ G.symm.toLinearMap) W = 0 ↔ φ (loopOrbitVector hN K w) = 0 := by
  have h1 : (fun x => Matrix.of fun i j =>
      (unitaryPoint N (surfaceHom ρ (PresentedGroup.of x))).ofConv
        (SpecialLinearFunctions.entry ℂ N i j)) = ρ.value :=
    funext fun x => Matrix.ext fun i j =>
      (unitaryPoint_entry _ i j).trans (congrArg (·.1 i j) (surfaceHom_of ρ x))
  obtain ⟨χ, hχ, h2⟩ := hT.exists_forall_apply_eq hx hN hg hh hU hL hW (h1 ▸ hw : IsGluingOf _ _ w)
  rw [CellDatum.VacuumModule.value_comp_symm hG E hLE hv, h2 K φ hφ, mul_eq_zero,
    or_iff_right (pow_ne_zero K hχ)]

/-- **The vacua of the half-plane are sections over the stacks of bundles** of all ranks on the
curve that it covers: those of the powers of a root of the determinant line bundles.  The section of
a vacuum is zero at a flat unitary bundle exactly if the vacuum is zero at the words that glue the
bundle. -/
theorem exists_isDeterminantRoot_vacuaFibre {X : Over (Spec (CommRingCat.of ℂ))}
    [IsSmoothProjectiveCurve X.hom] {P : ℂ → Surface (RationalFunctions X)} (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hP : IsUniformisation (mirrorMarking h) P) :
    ∃ (C : TwoChartCover X.hom) (U : Cover (mirrorHom h) C.toTwoChartCurve) (d : ℕ),
      U.IsPointed d ∧ U.IsInduced P ∧
      ∀ {N : ℕ} [NeZero N] (hN : 2 ≤ N), ∃ ℒ : StackModule (Bun.toBase (C := X)
        (G := (Spec (.of (SpecialLinearFunctions ℂ N))).asOver (Spec (.of ℂ)))),
        FurtherNotions.IsDeterminantRoot X (ComplementaryLemmas.specialLinearStandard N).traceForm ℒ ∧
        ∀ k : ℕ, ∃ e : (ℒ.tensorPow k).sections ≃+ vacuaFibre hN k (mirrorMarking h),
          (∀ (c : ℂ) s, e ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c • s) = c • e s) ∧
          ∀ {ρ : Rep g N} {T : TwoChartTorsor (SpecialLinearFunctions ℂ N) C.toTwoChartCurve ℂ}
            (M : Model T) {w : List (RootFactor N)},
            U.IsFlatAt (unitaryPoint N) (surfaceHom ρ) T (AlgHom.id ℂ ℂ) → Glues h ρ w →
              ∀ s, s.1 M.obj = 0 ↔ (e s).1 (loopOrbitVector hN k w) = 0 := by
  have h1 := FurtherProofs.CompactFactors.exists_ratPlace_eq (P Complex.I)
  obtain ⟨x, hx⟩ := h1
  have h2 := exists_isUniformizerAt x
  obtain ⟨t, ht⟩ := h2
  have h3 := BasicBundle.Theta.exists_twoChartCover_line x
  obtain ⟨C, L₁, l, hC, hL₁, hl, hLC⟩ := h3
  have h4 := exists_isPointed_disc hg hh hP hx.symm ht hC
  obtain ⟨U, d, E, σ, L, hU, hUP, hσ, hσ1, hL, hLE, hreg⟩ := h4
  refine ⟨C, U, d, hU, hUP, fun {N} _ hN => ?_⟩
  choose T hv hT using fun K => exists_vacuumModule_equiv hN K hσ hσ1
  have h5 : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨n, rfl⟩ := h5
  choose V G₀ hv₀ hG₀ using SlCell.exists_vacuumModule n hN
  -- the vacuum modules in the two coordinates
  let G (K : ℕ) := (T K).trans (G₀ K)
  have hGv (K : ℕ) : G K (CFT.slHighestVector hN (vacuumWeight hN K)) = (V K).v₀ :=
    (congrArg (G₀ K) (hv K)).trans (hv₀ K)
  have hG (K : ℕ) (f x u) : G K ((vacuumRep hN K).toLieHom (loop _ _ (f ⊗ₜ x)) u) =
      (V K).ρ.toLieHom (loop _ _ (σ f ⊗ₜ SlCell.tangent (n + 2) x)) (G K u) :=
    (congrArg (G₀ K) (hT K f x u)).trans (hG₀ K _ _ _)
  have hmem (K : ℕ) := mem_vacuaFibre_iff_comp_symm hN K E hLE hreg
    (SlCell.tangent (n + 2)).toLinearEquiv.toEquiv (hG K)
  -- the line bundle
  have h6 := Submodule.exists_mem_ne_zero_of_ne_bot
    (hP.vacuaFibre_ne_bot (mirrorMarking_centre hh) hN 1)
  obtain ⟨φ, hφ, hφ₀⟩ := h6
  have := SlCell.isSimple_pointDerivation n
  have := MainEquivalence.isDomain_specialLinearFunctions ℂ (n + 1)
  have : ConnectedSpace (PrimeSpectrum (SpecialLinearFunctions ℂ (n + 2))) := inferInstance
  have : Module.Finite ℤ
    (Module.Dual ℤ (MainEquivalence.sumZero (ULift.{0} (Fin (n + 2))))) := inferInstance
  have h7 := CellDatum.exists_isDeterminantRoot (SlCell.span_coroot n) SlCell.exists_lie_rootVector
    E hL₁ hl hLC (V 1) ((hmem 1 φ).1 hφ) fun h0 => hφ₀ (LinearMap.ext fun v => by
      simpa using DFunLike.congr_fun h0 (G 1 v))
  obtain ⟨ℒ, hℒ, hsec⟩ := h7
  refine ⟨ℒ, SlCell.affineDatum_form n ▸ hℒ, fun k => ?_⟩
  have h8 := hsec k (V k)
  obtain ⟨e, he, he'⟩ := h8
  let F : vacuaFibre hN k (mirrorMarking h) ≃ₗ[ℂ] (V k).vacua E :=
    LinearEquiv.ofSubmodules (G k).symm.dualMap _ _ (Submodule.ext fun ψ =>
      (Submodule.mem_map_equiv _).trans ((hmem k _).trans (iff_of_eq (congrArg (· ∈ (V k).vacua E)
        ((G k).symm.dualMap.apply_symm_apply ψ)))))
  refine ⟨e.trans F.symm.toAddEquiv, fun c s => ?_, fun {ρ T} M {w} hT hw s => ?_⟩
  · exact (congrArg F.symm (he c s)).trans (map_smul F.symm c _)
  have h9 := (SlCell.datum n).exists_isGluedBy_word E (SlCell.span_coroot n) T
  obtain ⟨W, hW⟩ := h9
  have h10 : (e s).1 = (F.symm (e s)).1 ∘ₗ (G k).symm.toLinearMap :=
    congrArg Subtype.val (F.apply_symm_apply (e s)).symm
  exact (he' M hW s).trans ((iff_of_eq (congrArg ((V k).value E · W = 0) h10)).trans
    (hT.value_eq_zero_iff SlCell.pointMatrix_x E hLE hN hg hh hU hL (fun f a u =>
      (hG k f _ u).trans (congrArg (fun y => (V k).ρ.toLieHom (loop _ _ (σ f ⊗ₜ y)) (G k u))
        (SlCell.rootVector_eq a).symm)) (hGv k) (F.symm (e s)).2 hW hw))

end UnitaryBundles

end
