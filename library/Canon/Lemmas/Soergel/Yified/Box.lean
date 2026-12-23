import Canon.Lemmas.Soergel.Trace
import Canon.Lemmas.Soergel.Yified.Strict

/-!
# Two twisted actions on a tensor product over the ground ring

Two twisted actions on `M` and `N` give homotopies `ξ i ⊗ 1 + 1 ⊗ η (σ i)` on `boxtimes M N`,
which commute with the actions of all `n + n` pairs of variables, and so a differential
`HH(d) + ∑ i, y (lab i) HH(ξ i ⊗ 1 + 1 ⊗ η (σ i))` on its Hochschild cohomology.

## Main definitions

* `Soergel.TwistedAction.boxXi`, `Soergel.TwistedAction.boxD`, `Soergel.TwistedAction.boxTheta`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type} {M N : BimoduleComplex k n}
  {σ τ : Equiv.Perm (Fin n)}

/-- A tensor product of a map of each factor that commute with all their actions commutes with
all the variables of `boxtimes M N`. -/
theorem tensorProductMap_mem_biHom {f : Module.End k M.carrier} {g : Module.End k N.carrier}
    (hf : f ∈ biHom M M) (hg : g ∈ biHom N N) :
    TensorProduct.map f g ∈ biHom (boxtimes M N) (boxtimes M N) := by
  have key : ∀ (u : Module.End k M.carrier) (v : Module.End k N.carrier) (t),
      (∀ m, f (u m) = u (f m)) → (∀ m', g (v m') = v (g m')) →
        TensorProduct.map f g (TensorProduct.map u v t) =
          TensorProduct.map u v (TensorProduct.map f g t) := fun u v t hu hv =>
    LinearMap.congr_fun (f := TensorProduct.map f g ∘ₗ TensorProduct.map u v)
      (g := TensorProduct.map u v ∘ₗ TensorProduct.map f g)
      (TensorProduct.ext' fun m m' => by simp [hu, hv]) t
  constructor <;> intro i t <;> refine Fin.addCases (fun q => ?_) (fun q => ?_) i <;>
    dsimp only [boxtimes] <;> first
      | (rw [Fin.addCases_left]
         first
          | exact key (M.xl q) LinearMap.id t (hf.1 q) (fun _ => rfl)
          | exact key LinearMap.id (N.xr q) t (fun _ => rfl) (hg.2 q))
      | (rw [Fin.addCases_right]
         first
          | exact key (M.xr q) LinearMap.id t (hf.2 q) (fun _ => rfl)
          | exact key LinearMap.id (N.xl q) t (fun _ => rfl) (hg.1 q))

/-- The homotopy `ξ i ⊗ 1 + 1 ⊗ η (σ i)` on `boxtimes M N`, with the sign of the graded tensor
product. -/
def boxXi (T : TwistedAction M σ) (T' : TwistedAction N τ) (i : Fin n) :
    (boxtimes M N).biCentralizer :=
  ⟨TensorProduct.map (T.ξ i) LinearMap.id + TensorProduct.map M.sign (T'.ξ (σ i)),
    mem_biCentralizer_of_mem_biHom (add_mem
      (tensorProductMap_mem_biHom (mem_biHom_of_mem_biCentralizer (T.xi_mem_biCentralizer i))
        (IsBimodHom.id N).mem_biHom)
      (tensorProductMap_mem_biHom (IsBimodHom.sign M).mem_biHom
        (mem_biHom_of_mem_biCentralizer (T'.xi_mem_biCentralizer (σ i)))))⟩

/-- The differential `HH(d) + ∑ i, y (lab i) HH(ξ i ⊗ 1 + 1 ⊗ η (σ i))` of `boxtimes M N`. -/
abbrev boxD (T : TwistedAction M σ) (T' : TwistedAction N τ) (lab : Fin n → ι) :
    Module.End k (MvPolynomial ι k ⊗[k] (boxtimes M N).HochschildTotal Finset.univ) :=
  extensionDifferential lab ((boxtimes M N).hochschildDifferential Finset.univ)
    fun i => (boxtimes M N).hochschildEnd Finset.univ (T.boxXi T' i)

theorem commute_boxD_wedge (T : TwistedAction M σ) (T' : TwistedAction N τ) (lab : Fin n → ι)
    (i : Fin (n + n)) :
    Commute (T.boxD T' lab)
      (scalarEnd ι ((boxtimes M N).hochschildWedge Finset.univ i)) :=
  (commute_scalarEnd_extensionDifferential
    ((boxtimes M N).commute_hochschildEnd_hochschildWedge Finset.univ _ i).symm
    (fun _ => ((boxtimes M N).commute_hochschildEnd_hochschildWedge Finset.univ _ i).symm)
    lab).symm

/-- The exterior generator of one of the `n + n` slots of `boxtimes M N` on the homology. -/
abbrev boxTheta (T : TwistedAction M σ) (T' : TwistedAction N τ) (lab : Fin n → ι)
    (i : Fin (n + n)) : Module.End k (OperatorHomology (T.boxD T' lab)) :=
  OperatorHomology.act _ (T.commute_boxD_wedge T' lab i)

end TwistedAction

end Soergel
