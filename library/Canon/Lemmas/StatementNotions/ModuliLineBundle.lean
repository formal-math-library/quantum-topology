/-
Line bundles over the moduli space as smooth Hermitian line bundles.
-/
import Canon.Lemmas.FurtherTheory.VectorBundleCharts
import Canon.Lemmas.Supplements.PrequantumIntegrality.Power
import Canon.Lemmas.Manifold.EuclideanTransfer
import Canon.Lemmas.Manifold.HermitianLineConnection.UnitBundle.HorizontalLift
import Canon.Lemmas.QuantumRep.SUnCoprime
import Canon.Lemmas.StatementNotions.CircleBundleComap
import Canon.Lemmas.Topology.ClassicalManifoldBundle

/-!
# Line bundles over the moduli space

A `Supplements.ModuliLineBundle` over the moduli space of flat `SU(n)`-connections is given by a
circle bundle.  Over the irreducible locus, a smooth manifold, it consists of the unit vectors of a
Hermitian line bundle with a unitary connection.  For coprime rank and degree this locus is all of
the moduli space, and every Hermitian line bundle with a unitary connection occurs.

## Main definition

* `Supplements.ModuliLineBundle.circleBundle`: the circle bundle over the irreducible locus.

## Main results

* `Supplements.ModuliLineBundle.exists_lineBundle`: each comes from a Hermitian line bundle.
* `Supplements.ModuliLineBundle.exists_of_lineBundle`: each Hermitian line bundle gives one.
-/

open Bundle FlatConnection Manifold QuantumRep.SUn StatementNotions
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.ModuliLineBundle

variable {g n : ℕ} {d : ZMod n} [Fact (2 ≤ g)]

/-- The smooth structure of the irreducible locus. -/
local instance : ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d) :=
  (moduliAtlas Fact.out n d).1

local instance : IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d) :=
  (moduliAtlas Fact.out n d).2.1

/-- The circle bundle of a line bundle over the irreducible locus, with the curvature of its
connection. -/
def circleBundle (L : ModuliLineBundle g n d) : PrequantumCircleBundle (𝓡 (moduliDim g n))
    (irreducibleModuli g n d) (𝓡 (moduliDim g n + 1)) L.Smooth :=
  let := L.irrAction
  have hfree (c : Circle) (p : L.Smooth) (h : c • p = p) : c = 1 :=
    L.free c p.1 (congrArg Subtype.val h)
  have hfib (p q : L.Smooth) : L.projSmooth p = L.projSmooth q ↔ ∃ c : Circle, c • p = q :=
    Subtype.ext_iff.trans ((L.proj_eq_iff _ _).trans
      (exists_congr fun c => ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩))
  have hinv (c : Circle) (p : L.Smooth) (v : TangentSpace (𝓡 (moduliDim g n + 1)) p) :
      L.θ (c • p) (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) (fun q => c • q) p v) =
        L.θ p v := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective c
    exact L.θ_invariant t p v
  have h := exists_hasCurvatureForm L.contMDiff_θ L.contMDiff_rotation L.θ_vertical hinv hfree
    L.surjective_proj hfib L.contMDiff_proj L.surjective_mfderiv_proj
  { form := h.choose
    free := hfree
    contMDiff_rotation := L.contMDiff_rotation
    proj := L.projSmooth
    surjective_proj := L.surjective_proj
    proj_eq_iff := hfib
    contMDiff_proj := L.contMDiff_proj
    surjective_mfderiv_proj := L.surjective_mfderiv_proj
    θ := L.θ
    contMDiff_θ := L.contMDiff_θ
    θ_vertical := L.θ_vertical
    θ_invariant := hinv
    curvature := h.choose_spec }

/-- **Every line bundle over the moduli space is a Hermitian line bundle** with a unitary connection
over the irreducible locus, given by the circle bundle of its unit vectors. -/
theorem exists_lineBundle (L : ModuliLineBundle g n d) :
    ∃ (V : irreducibleModuli g n d → Type) (_ : TopologicalSpace (TotalSpace ℂ V))
      (_ : ∀ x, NormedAddCommGroup (V x)) (_ : ∀ x, InnerProductSpace ℂ (V x))
      (_ : FiberBundle ℂ V) (_ : VectorBundle ℝ ℂ V)
      (_ : ContMDiffVectorBundle ∞ ℂ V (𝓡 (moduliDim g n)))
      (D : PrequantumConnection (𝓡 (moduliDim g n)) V L.circleBundle.form)
      (e : Π p, V (L.circleBundle.proj p)), L.circleBundle.IsUnitBundle D e := by
  have := L.toNeZero
  have := FurtherTheory.Faithful.t2Space_moduli (g := g) (n := n) (d := d)
  exact L.circleBundle.exists_lineBundle

/-- **Every Hermitian line bundle with a unitary connection** over the moduli space, for coprime
rank and degree, is a line bundle over the moduli space, given by its unit vectors. -/
theorem exists_of_lineBundle [NeZero n] (hd : Nat.Coprime d.val n)
    {V : irreducibleModuli g n d → Type} [TopologicalSpace (TotalSpace ℂ V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle ℂ V]
    [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V (𝓡 (moduliDim g n))]
    {Ω : Π x : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) x →L[ℝ]
      TangentSpace (𝓡 (moduliDim g n)) x →L[ℝ] ℝ}
    (D : PrequantumConnection (𝓡 (moduliDim g n)) V Ω) :
    ∃ (L : ModuliLineBundle g n d) (e : Π p, V (L.circleBundle.proj p)),
      L.circleBundle.IsUnitBundle D e := by
  have hirr := irreducibleModuli_eq_univ (g := g) hd
  have := FurtherTheory.Faithful.t2Space_moduli (g := g) (n := n) (d := d)
  have := FurtherTheory.Faithful.compactSpace_moduli (g := g) (n := n) (d := d)
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ isCompact_univ)
  obtain ⟨w, hw, hΩ⟩ := D.exists_hasCurvature_lineConnection
  let B := D.lineConnection
  have : T2Space B.UnitBundle := FurtherTheory.VectorBundleCharts.t2Space_totalSpace Circle _
  have : CompactSpace B.UnitBundle :=
    Trivialization.compactSpace_of_forall (F := Circle) (p := (TotalSpace.proj : B.UnitBundle → _))
      fun b => ⟨B.circleCore.localTrivAt b, B.circleCore.mem_localTrivAt_baseSet b⟩
  have : ContinuousSMul Circle B.UnitBundle :=
    ⟨continuous_circle_smul HermitianLineConnection.contMDiff_rotation.continuous⟩
  let e : {p : B.UnitBundle // p.proj.1 ∈ irreducibleModuli g n d} ≃ₜ B.UnitBundle :=
    { toFun := Subtype.val
      invFun := fun p => ⟨p, p.proj.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  obtain ⟨_, _, he, he'⟩ := e.exists_euclidean_chartedSpace_of_finrank
    ((𝓡 (moduliDim g n)).prod (𝓡 1)) (k := moduliDim g n + 1) (by simp)
  let ψ : {p : B.UnitBundle // p.proj.1 ∈ irreducibleModuli g n d}
      ≃ₘ⟮𝓡 (moduliDim g n + 1), (𝓡 (moduliDim g n)).prod (𝓡 1)⟯ B.UnitBundle :=
    ⟨e.toEquiv, he, he'⟩
  let : MulAction Circle {p : B.UnitBundle // p.proj.1 ∈ irreducibleModuli g n d} :=
    { smul := fun c p => ⟨c • p.1, p.2⟩
      one_smul := fun p => Subtype.ext (one_smul Circle p.1)
      mul_smul := fun a b p => Subtype.ext (mul_smul a b p.1) }
  let C₀ := PrequantumCircleBundle.ofLineConnection hw hΩ
  let C := C₀.comap ψ fun _ _ => rfl
  have hproj : Continuous fun p : B.UnitBundle => p.proj.1 :=
    continuous_subtype_val.comp HermitianLineConnection.contMDiff_proj_unitBundle.continuous
  let L : ModuliLineBundle g n d :=
    { two_le_genus := Fact.out
      Total := B.UnitBundle
      proj := fun p => p.proj.1
      isQuotientMap_proj := hproj.isClosedMap.isQuotientMap hproj fun m => by
        obtain ⟨p, hp⟩ := C₀.surjective_proj ⟨m, hirr ▸ Set.mem_univ m⟩
        exact ⟨p, congrArg Subtype.val hp⟩
      proj_eq_iff := fun p q => Subtype.ext_iff.symm.trans (C₀.proj_eq_iff p q)
      free := C₀.free
      contMDiff_proj := C.contMDiff_proj
      surjective_mfderiv_proj := C.surjective_mfderiv_proj
      contMDiff_rotation := C.contMDiff_rotation
      θ := C.θ
      contMDiff_θ := C.contMDiff_θ
      θ_vertical := C.θ_vertical
      θ_invariant := fun t => C.θ_invariant (Circle.exp t)
      exists_horizontal_lift := fun γ hγ => by
        let ρ (t : ℝ) : IrreducibleRep g n d :=
          ⟨γ t, FurtherTheory.Faithful.isIrreducible_of_mk_mem (hirr ▸ Set.mem_univ _)⟩
        have hρ : IsSmoothRepCurve ρ := fun x i j => by
          simpa only [ρ, IrreducibleRep.holonomy, FreeGroup.lift_apply_of] using hγ x i j
        obtain ⟨c, hc, hch⟩ := HermitianLineConnection.exists_isHorizontalAt (B := B)
          (γ := fun t => (ρ t).toModuli) (ContMDiff.of_le (fun t =>
            FurtherTheory.Faithful.IsModuliAtlas.contMDiffAt_toModuli (moduliAtlas Fact.out n d).2.2
              (two_pos.trans_le Fact.out) (FurtherTheory.Faithful.isSmoothRepCurve_iff.1 hρ t))
                ENat.LEInfty.out)
        refine ⟨c, continuous_iff_continuousAt.2 fun t => (hch t).1.continuousAt,
          fun t => congrArg Subtype.val (hc t), fun t q hq => ?_⟩
        have h1 : MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) q t :=
          ((he'.mdifferentiableAt (by simp)).comp t (hch t).1).congr_of_eventuallyEq
            (hq.mono fun s hs => Subtype.ext hs)
        exact ⟨h1, (congrArg (C₀.θ (ψ (q t))) (mfderiv_comp_apply t
          (he.mdifferentiableAt (by simp)) h1 (1 : ℝ)).symm).trans
            (isHorizontalAt_congr (hch t) (q' := ψ ∘ q) hq).2⟩ }
  have h := (PrequantumCircleBundle.isUnitBundle_ofLineConnection D hw hΩ).comap ψ fun _ _ => rfl
  exact ⟨L, _, ⟨h.1, h.2, h.3⟩⟩

end Supplements.ModuliLineBundle
