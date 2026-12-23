import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.ShellGenerators
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.TreeModel
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic

/-!
# Homomorphisms of the group of a shell to the group of two elements

A homomorphism from the fundamental group of a shell, cut along edges with a hole model, to a
group of exponent two takes one value on the meridians of each cut edge, and with the values on the
loops crossing the cut edges these values determine it.

## Main results

* `Canon.GraphThickening.exists_shellHom_coords`
-/

noncomputable section

open Set Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans refl_trans trans_refl)
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

/-- On two classes of one loop a homomorphism to a commutative group of exponent two agrees. -/
theorem IsLoopClass.hom_eq {X A : Type*} [TopologicalSpace X] [CommGroup A]
    (hA : ∀ a : A, a * a = 1) {x p : X} {z z' : FundamentalGroup X x} {m : Quotient p p}
    (h : IsLoopClass z m) (h' : IsLoopClass z' m) (ψ : FundamentalGroup X x →* A) :
    ψ z = ψ z' := by
  have hinv : ∀ a : A, a⁻¹ = a := fun a => inv_eq_of_mul_eq_one_right (hA a)
  have key : ∀ r r' : Quotient x p, ψ (FundamentalGroup.fromPath ((r'.trans m).trans r'.symm)) =
      ψ (FundamentalGroup.fromPath ((r.trans m).trans r.symm)) := fun r r' => by
    set w := FundamentalGroup.fromPath ((r.trans m).trans r.symm)
    set u := FundamentalGroup.fromPath (r'.trans r.symm)
    have e : FundamentalGroup.fromPath ((r'.trans m).trans r'.symm) = u⁻¹ * w * u := by
      induction r using Path.Homotopic.Quotient.ind with | mk r => ?_
      induction r' using Path.Homotopic.Quotient.ind with | mk r' => ?_
      change _ = ((cls r').trans (cls r).symm).trans
        ((((cls r).trans m).trans (cls r).symm).trans ((cls r').trans (cls r).symm).symm)
      simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        Path.trans_symm, Path.symm_symm]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, trans_assoc]
      rw [← trans_assoc (cls r).symm (cls r), symm_trans, refl_trans,
        ← trans_assoc (cls r).symm (cls r), symm_trans, refl_trans]
    rw [e, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  have e : ψ z = ψ (FundamentalGroup.fromPath ((r.trans m).trans r.symm)) := by
    rcases hr with hr | hr
    · rw [hr]
    · rw [← hr, map_inv, hinv]
  have e' : ψ z' = ψ (FundamentalGroup.fromPath ((r'.trans m).trans r'.symm)) := by
    rcases hr' with hr' | hr'
    · rw [hr']
    · rw [← hr', map_inv, hinv]
  rw [e, e', key r r']

namespace GraphThickening

variable {X : Type*} [TopologicalSpace X] {T : GraphThickening X} {E : Finset (Fin T.edgeCount)}

/-- A shell is path connected when it is so cut along some edges. -/
theorem isPathConnected_shell (hC : IsPathConnected (T.cutShell (E : Set (Fin T.edgeCount)))) :
    IsPathConnected T.shell := by
  obtain ⟨x₀, hx₀⟩ := hC.nonempty
  refine ⟨x₀, hx₀.1, fun {y} hy => ?_⟩
  by_cases h : y ∈ T.cutShell (E : Set (Fin T.edgeCount))
  · exact (hC.joinedIn _ hx₀ _ h).mono sdiff_subset
  · obtain ⟨i, -, hyi⟩ := mem_iUnion₂.1 (not_not.1 fun h' => h ⟨hy, h'⟩)
    obtain ⟨hyt, hp⟩ := mem_midSlice.1 hyi
    have hyl : y ∈ T.layer i (Ioo 0 1) :=
      (mem_layer subset_rfl).2 ⟨hyt, hy, hp ▸ ⟨by norm_num, by norm_num⟩⟩
    exact ((hC.joinedIn _ hx₀ _ (meridian_side_mem_cutShell (i := i) false 0)).mono
      sdiff_subset).trans (((isPathConnected_layer (convex_Ioo (0 : ℝ) 1) subset_rfl
        (nonempty_Ioo.2 one_pos)).joinedIn _ (meridian_mem_layer (sideProgress_mem false).1 0) _
          hyl).mono (layer_subset_shell subset_rfl))

/-- The value on the meridians of each cut edge and one more value for each cut edge determine a
homomorphism of the group of the shell to a commutative group of exponent two. -/
theorem exists_shellHom_coords
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E)
    (x : T.shell) {A : Type*} [CommGroup A] (hA : ∀ a : A, a * a = 1) :
    ∃ v : (FundamentalGroup T.shell x →* A) → (E → A) × (E → A), Function.Injective v ∧
      ∀ ψ (i : E) (b : Bool) z, T.IsEndClass z ((i : Fin T.edgeCount), b) →
        ψ z = (v ψ).1 i := by
  classical
  obtain ⟨hconn, x₀, l, c, hc, hl, hend⟩ := hmodel
  obtain ⟨d, -, hgen⟩ := exists_generators_shell hconn x₀
  let y₀ : T.shell := ⟨x₀, x₀.2.1⟩
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_shell hconn)
  set f := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath y₀ x)
  let ι := FundamentalGroup.map
    (setInclusion (A := T.cutShell (E : Set (Fin T.edgeCount))) (B := T.shell) sdiff_subset) x₀
  have hlayer : ∀ i : Fin T.edgeCount, T.layer i (Ioo 0 1) ⊆ T.shell := fun _ =>
    layer_subset_shell subset_rfl
  have hmer : ∀ (i : E) (b : Bool), T.IsEndClass (f (ι (c (i.1, b)))) (i.1, b) := fun i b =>
    ((hend _ ((hl _).2 i.2)).map sdiff_subset).base _
  have hval : ∀ (ψ : FundamentalGroup T.shell x →* A) (i : E) (b : Bool) z,
      T.IsEndClass z ((i : Fin T.edgeCount), b) → ψ z = ψ (f (ι (c (i.1, false)))) :=
    fun ψ i b z hz => ((hz.isLoopClass_middle (hlayer _)).hom_eq hA
      ((hmer i false).isLoopClass_middle (hlayer _)) ψ)
  refine ⟨fun ψ => (fun i => ψ (f (ι (c (i.1, false)))), fun i => ψ (f (d i))), fun ψ ψ' h => ?_,
    hval⟩
  have h1 : ∀ e ∈ l, ψ (f (ι (c e))) = ψ' (f (ι (c e))) := fun e he => by
    obtain ⟨i, b⟩ := e
    rw [hval ψ ⟨i, (hl _).1 he⟩ b _ (hmer ⟨i, (hl _).1 he⟩ b),
      hval ψ' ⟨i, (hl _).1 he⟩ b _ (hmer ⟨i, (hl _).1 he⟩ b)]
    exact congrFun (congrArg Prod.fst h) ⟨i, (hl _).1 he⟩
  have h2 : ψ.comp f.toMonoidHom = ψ'.comp f.toMonoidHom := by
    refine MonoidHom.eq_of_eqOn_dense hgen ?_
    rintro a (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · exact DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense hc.closure_eq
        (f := (ψ.comp f.toMonoidHom).comp ι) (g := (ψ'.comp f.toMonoidHom).comp ι)
        (by rintro _ ⟨e, he, rfl⟩; exact h1 e he)) r
    · exact congrFun (congrArg Prod.snd h) i
  ext a
  simpa using DFunLike.congr_fun h2 (f.symm a)

end GraphThickening

end Canon
