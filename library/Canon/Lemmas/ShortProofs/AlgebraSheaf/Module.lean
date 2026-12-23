import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion
import Canon.ShortProofs.AlgebraSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# The module underlying a sheaf of algebras, and quasi-coherence

A sheaf of rings `A` on a scheme `X` with a map `ι` from the structure sheaf has an underlying
`O_X`-module.  It is quasi-coherent, that is, locally the cokernel of a map between free modules,
exactly when restriction of the sections of `A` from an affine open `U` to a basic open `D(g)`
inverts `g` and nothing else.

## Main results

* `ShortProofs.AlgebraSheaf.toModules`: the underlying `O_X`-module.
* `ShortProofs.AlgebraSheaf.isQuasicoherent_toModules_iff`: quasi-coherence in terms of basic opens.
-/

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

noncomputable section

namespace ShortProofs.AlgebraSheaf

variable {X : Scheme.{u}}

/-- The `O_X`-module underlying a sheaf of rings `A` with a map `ι : O_X ⟶ A`: the sheaf `A`, on
which a function `r` acts as left multiplication by `ι r`. -/
def toModules {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (ι : X.ringCatSheaf ⟶ A) :
    X.Modules :=
  (SheafOfModules.restrictScalars.{u} ι).obj (SheafOfModules.unit A)

variable {A : TopCat.Sheaf RingCat.{u} X} {ι : X.ringCatSheaf ⟶ A}

/-- The underlying module of a sheaf of algebras is quasi-coherent exactly when the restriction of
its sections from an affine open to a basic open inverts the function and nothing else. -/
theorem isQuasicoherent_toModules_iff :
    (toModules ι).IsQuasicoherent ↔ ∀ (U : X.affineOpens) (g : Γ(X, U)), InvertsOn A ι U g := by
  rw [Scheme.Modules.isQuasicoherent_iff_forall_isLocalizingOn]
  have hres (U : X.Opens) (g : Γ(X, U)) (n : ℕ) :
      ι.hom.app (op (X.basicOpen g)) (X.presheaf.map (homOfLE (X.basicOpen_le g)).op g ^ n) =
        A.presheaf.map (homOfLE (X.basicOpen_le g)).op (ι.hom.app (op U) g ^ n) :=
    (congrArg (ι.hom.app (op (X.basicOpen g))).hom (map_pow (X.presheaf.map _).hom g n).symm).trans
      ((congr($(ι.hom.naturality (homOfLE (X.basicOpen_le g)).op) (g ^ n))).trans
        (congrArg (A.presheaf.map _).hom (map_pow (ι.hom.app (op U)).hom g n)))
  have hpow (U : X.Opens) (r : Γ(X, U)) (n : ℕ) :
      ι.hom.app (op U) (r ^ n) = ι.hom.app (op U) r ^ n := map_pow (ι.hom.app (op U)).hom r n
  refine ⟨fun h U g => ⟨?_, fun y => ?_, fun a ha => ?_⟩,
    fun h U hU => ⟨fun g s => ?_, fun g t ht => ?_⟩⟩
  · have := (X.toRingedSpace.isUnit_res_basicOpen g).map (ι.hom.app (op (X.basicOpen g))).hom
    have h1 := hres U g 1
    simp only [pow_one] at h1
    exact h1 ▸ this
  · obtain ⟨n, t, ht⟩ := (h U U.2).exists_lift g y
    exact ⟨t, n, ht.trans (congrArg (· * y) (hres U g n))⟩
  · obtain ⟨n, hn⟩ := (h U U.2).exists_torsion g a ha
    exact ⟨n, (congrArg (· * a) (hpow U g n)).symm.trans hn⟩
  · obtain ⟨t, n, ht⟩ := (h ⟨U, hU⟩ g).2.1 s
    exact ⟨n, t, ht.trans (congrArg (· * (show A.presheaf.obj (op (X.basicOpen g)) from s))
      (hres U g n)).symm⟩
  · obtain ⟨n, hn⟩ := (h ⟨U, hU⟩ g).2.2 t ht
    exact ⟨n, (congrArg (· * (show A.presheaf.obj (op U) from t)) (hpow U g n)).trans hn⟩

end ShortProofs.AlgebraSheaf
