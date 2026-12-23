import Canon.Lemmas.Topology.TorusLoop
import Canon.Lemmas.SingularHomology.CirclePower
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Describing first homology by loops

We make Mathlib's first singular homology `H₁(X; R)` computable by working with paths.

Every path gives a singular `1`-simplex (`Hurewicz.pathSimplex`), and hence every finite
`R`-combination of paths gives a singular `1`-chain. Homology injects into the quotient of the
chains by the boundaries, so equalities of classes may be tested in that quotient. There, the
concatenation of paths becomes a sum and homotopic paths become equal
(`Hurewicz.pathClass_trans`, `Hurewicz.pathClass_eq_of_homotopic`).

## Contents

* `FirstHomology.Singular.kap` sends a cycle made of paths to its homology class, naturally in
  the space.
* `FirstHomology.cls` is the class of a single loop; by `cls_span` such classes generate.
* `FirstHomology.Coc` consists of the additive functions of paths that are invariant under
  homotopy, and `FirstHomology.pair` is the linear form on homology given by such a function.
* `FirstHomology.circleEquiv` identifies `H₁(S¹; R)` with `R` through the winding number.
* `FirstHomology.torusBasis` is the basis of the torus formed by meridian and longitude, and
  `FirstHomology.torusForm` is the alternating form taking the value `1` on it.
* `FirstHomology.ker_bdryIncl` shows that the kernel of the map from the torus to the solid torus
  is spanned by the meridian.
-/

noncomputable section

open CategoryTheory AlgebraicTopology
open Simplicial Set Topology

namespace FirstHomology

section Chains

variable (R : Type) [Ring R]
  (X : Type) [TopologicalSpace X]

/-- `H₁(X; R)`, the singular homology of `X` in degree one. -/
abbrev H1 : ModuleCat.{0} R :=
  ((singularHomologyFunctor (ModuleCat.{0} R) 1).obj
    (ModuleCat.of R R)).obj (TopCat.of X)

/-- The simplicial set formed by the singular simplices of `X`. -/
abbrev singularSet : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of X)

/-- The complex of singular chains of `X` over `R`. -/
abbrev singularComplex :
    ChainComplex (ModuleCat.{0} R) ℕ := SSet.chainComplex (singularSet X) (ModuleCat.of R R)

/-- Paths in `X`, bundled together with their two end points. -/
abbrev Pth : Type := Σ x : X, Σ y : X, Path x y

/-- The boundary operator on combinations of paths, taking a path to its end minus its start. -/
def bd :
    (Pth X →₀ R) →ₗ[R] (X →₀ R) :=
  Finsupp.linearCombination R fun u => Finsupp.single u.2.1 1 - Finsupp.single u.1 1

/-- The combinations of paths whose boundary vanishes. -/
def Zc : Submodule R (Pth X →₀ R) :=
  (bd R X).ker

variable {X}

/-- Bundle a path with its end points. -/
def pth {x y : X} (u : Path x y) : Pth X := ⟨x, y, u⟩

/-- A single path, seen as a combination of paths. -/
def ch {x y : X} (u : Path x y) : Pth X →₀ R := Finsupp.single (pth u) 1

/-- The linear map `H₁(X; R) → H₁(Y; R)` of a continuous map. -/
def H1map {Y : Type} [TopologicalSpace Y]
    (g : C(X, Y)) : H1 R X →ₗ[R] H1 R Y :=
  ModuleCat.Hom.hom
    (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj
      (ModuleCat.of R R)).map (TopCat.ofHom g))

/-- Push a combination of paths forward along a continuous map. -/
def pmap {Y : Type} [TopologicalSpace Y]
    (g : C(X, Y)) : (Pth X →₀ R) →ₗ[R] (Pth Y →₀ R) :=
  Finsupp.lmapDomain R R fun u => pth (u.2.2.map g.continuous)

end Chains

namespace Singular

variable (R : Type) [Ring R]
  {X : Type} [TopologicalSpace X]

/-- A path, regarded as a singular `1`-simplex. -/
abbrev sim1 (u : Pth X) : singularSet X _⦋1⦌ := Hurewicz.pathSimplex u.2.2

/-- A point, regarded as a singular `0`-simplex. -/
abbrev sim0 (x : X) : singularSet X _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm x

/-- A continuous map on the standard triangle, regarded as a singular `2`-simplex. -/
abbrev sim2 (t : C(stdSimplex ℝ (Fin 3), X)) : singularSet X _⦋2⦌ := Hurewicz.mapSimplex 2 t

variable (X) in
/-- Recover a path from a singular `1`-simplex. -/
def pth1 (s : singularSet X _⦋1⦌) : Pth X := pth (Hurewicz.simplexPath s)

variable (X) in
lemma sim1_pth1 (s : singularSet X _⦋1⦌) : sim1 (pth1 X s) = s := by
  exact Hurewicz.pathSimplex_simplexPath s

lemma δ_zero_sim1 {x y : X} (u : Path x y) : (singularSet X).δ 0 (sim1 (pth u)) = sim0 y := by
  exact Hurewicz.δ_zero_pathSimplex u

lemma δ_one_sim1 {x y : X} (u : Path x y) : (singularSet X).δ 1 (sim1 (pth u)) = sim0 x := by
  exact Hurewicz.δ_one_pathSimplex u

section Triangles

variable {x y z : X} (u : Path x y) (v : Path y z)

/-- The triangle whose sides are `u`, `v` and the path `u` followed by `v`. -/
abbrev tcat : C(stdSimplex ℝ (Fin 3), X) := Hurewicz.transTriangle u v

lemma tcat0 : (singularSet X).δ 0 (sim2 (tcat u v)) = sim1 (pth v) := by
  exact Hurewicz.δ_zero_transTriangle u v

lemma tcat1 : (singularSet X).δ 1 (sim2 (tcat u v)) = sim1 (pth (u.trans v)) := by
  exact Hurewicz.δ_one_transTriangle u v

lemma tcat2 : (singularSet X).δ 2 (sim2 (tcat u v)) = sim1 (pth u) := by
  exact Hurewicz.δ_two_transTriangle u v

/-- The triangle that stays at the point `x`. -/
abbrev tconst (x : X) : C(stdSimplex ℝ (Fin 3), X) := ContinuousMap.const _ x

lemma tconst_face (x : X) (j : Fin 3) :
    (singularSet X).δ j (sim2 (tconst x)) = sim1 (pth (Path.refl x)) := rfl

variable {u} {u' : Path x y} (H : Path.Homotopy u u')

/-- The upper triangle in the square on which a homotopy of paths is defined. -/
abbrev tsq1 : C(stdSimplex ℝ (Fin 3), X) := Hurewicz.upperTriangle H

/-- The lower triangle in the square on which a homotopy of paths is defined. -/
abbrev tsq2 : C(stdSimplex ℝ (Fin 3), X) := Hurewicz.lowerTriangle H

lemma tsq1_0 : (singularSet X).δ 0 (sim2 (tsq1 H)) = sim1 (pth (Path.refl y)) := by
  exact Hurewicz.δ_zero_upperTriangle H

lemma tsq1_1 : (singularSet X).δ 1 (sim2 (tsq1 H)) = sim1 (pth (Hurewicz.diagPath H)) := by
  exact Hurewicz.δ_one_upperTriangle H

lemma tsq1_2 : (singularSet X).δ 2 (sim2 (tsq1 H)) = sim1 (pth u) := by
  exact Hurewicz.δ_two_upperTriangle H

lemma tsq2_0 : (singularSet X).δ 0 (sim2 (tsq2 H)) = sim1 (pth u') := by
  exact Hurewicz.δ_zero_lowerTriangle H

lemma tsq2_1 : (singularSet X).δ 1 (sim2 (tsq2 H)) = sim1 (pth (Hurewicz.diagPath H)) := by
  exact Hurewicz.δ_one_lowerTriangle H

lemma tsq2_2 : (singularSet X).δ 2 (sim2 (tsq2 H)) = sim1 (pth (Path.refl x)) := by
  exact Hurewicz.δ_two_lowerTriangle H

end Triangles

/-- The basic chain that a singular simplex defines. -/
def gen {n : ℕ} (s : singularSet X _⦋n⦌) : (singularComplex R X).X n :=
  ModuleCat.Hom.hom (SSet.ιChainComplex (singularSet X) (R := ModuleCat.of R R) s) (1 : R)

lemma d_gen_one (s : singularSet X _⦋1⦌) : ((singularComplex R X).d 1 0).hom (gen R s) =
    gen R ((singularSet X).δ 0 s) - gen R ((singularSet X).δ 1 s) := by
  have e := Hurewicz.ι_d_one (ModuleCat.of R R) s
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) 1

lemma d_sim1 (u : Pth X) : ((singularComplex R X).d 1 0).hom (gen R (sim1 u)) =
    gen R (sim0 u.2.1) - gen R (sim0 u.1) := by
  rw [d_gen_one R (sim1 u), Hurewicz.δ_one_pathSimplex, Hurewicz.δ_zero_pathSimplex]

variable (X) in
/-- Turn a combination of paths into a singular `1`-chain. -/
def c1 :
    (Pth X →₀ R) →ₗ[R] (singularComplex R X).X 1 :=
  Finsupp.linearCombination R fun u => gen R (sim1 u)

variable {R}

lemma c1_ch {x y : X} (u : Path x y) : c1 R X (ch R u) = gen R (sim1 (pth u)) := by
  simp [c1, ch]

lemma d_c1_zc (w : Zc R X) : ((singularComplex R X).d 1 0).hom (c1 R X w.1) = 0 := by
  have hw : bd R X w.1 = 0 := LinearMap.mem_ker.1 w.2
  -- The two boundary operators correspond to each other.
  have compat : ((singularComplex R X).d 1 0).hom ∘ₗ c1 R X =
      (Finsupp.linearCombination R fun x => gen R (sim0 x)) ∘ₗ bd R X := by
    refine Finsupp.lhom_ext fun u s => ?_
    simp [c1, bd, d_sim1, smul_sub]
  have h := LinearMap.congr_fun compat w.1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hw, map_zero] at h
  exact h

/-- A `1`-chain with zero boundary, as an element of the module of cycles. -/
def cyc (m : (singularComplex R X).X 1) (hm : ((singularComplex R X).d 1 0).hom m = 0) :
    (singularComplex R X).cycles 1 :=
  (singularComplex R X).cyclesMk m 0 (ChainComplex.next_nat_succ 0) hm

lemma iCycles_cyc (m : (singularComplex R X).X 1)
    (hm : ((singularComplex R X).d 1 0).hom m = 0) :
    ((singularComplex R X).iCycles 1).hom (cyc m hm) = m := by
  exact (singularComplex R X).i_cyclesMk m 0 (ChainComplex.next_nat_succ 0) hm

lemma cyc_eq {m : (singularComplex R X).X 1} {hm : ((singularComplex R X).d 1 0).hom m = 0}
    {v : (singularComplex R X).cycles 1}
    (hv : ((singularComplex R X).iCycles 1).hom v = m) : cyc m hm = v := by
  have inj := (ModuleCat.mono_iff_injective ((singularComplex R X).iCycles 1)).1 inferInstance
  exact inj ((iCycles_cyc m hm).trans hv.symm)

variable (R X) in
/-- The map from cycles of paths to singular `1`-chains, as a morphism of modules. -/
def zcι :
    ModuleCat.of R (Zc R X) ⟶ (singularComplex R X).X 1 :=
  ModuleCat.ofHom (Y := (singularComplex R X).X 1)
    (c1 R X ∘ₗ (Zc R X).subtype)

lemma zcι_d :
    zcι R X ≫ (singularComplex R X).d 1 0 = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
  exact d_c1_zc w

variable (R X) in
/-- The map taking a cycle of paths to the homology class it represents. -/
def kap : Zc R X →ₗ[R] H1 R X :=
  ModuleCat.Hom.hom
    ((singularComplex R X).liftCycles (zcι R X) 0
        (ChainComplex.next_nat_succ 0) zcι_d ≫
      (singularComplex R X).homologyπ 1)

lemma kap_apply (w : Zc R X) :
    kap R X w = ((singularComplex R X).homologyπ 1).hom (cyc (c1 R X w.1) (d_c1_zc w)) := by
  have e := (singularComplex R X).liftCycles_i (zcι R X) 0 (ChainComplex.next_nat_succ 0) zcι_d
  refine congrArg ((singularComplex R X).homologyπ 1).hom (Eq.symm (cyc_eq ?_))
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) w

variable (R X) in
/-- The image of a combination of paths in the quotient of the chains by the boundaries. -/
def opc : (Pth X →₀ R) →ₗ[R]
    (singularComplex R X).opcycles 1 := ((singularComplex R X).pOpcycles 1).hom ∘ₗ c1 R X

lemma opc_ch {x y : X} (u : Path x y) :
    opc R X (ch R u) = (Hurewicz.pathClass (ModuleCat.of R R) u).hom (1 : R) := by
  have e := c1_ch (R := R) u
  exact congrArg ((singularComplex R X).pOpcycles 1).hom e

lemma opc_trans {x y z : X} (u : Path x y) (v : Path y z) :
    opc R X (ch R (u.trans v)) = opc R X (ch R u) + opc R X (ch R v) := by
  simp only [Hurewicz.pathClass_trans, opc_ch]
  rfl

lemma opc_homotopic {x y : X} {γ v : Path x y} (huv : γ.Homotopic v) :
    opc R X (ch R γ) = opc R X (ch R v) := by
  rw [opc_ch γ, opc_ch v, Hurewicz.pathClass_eq_of_homotopic _ huv]

lemma opc_symm {x y : X} (u : Path x y) : opc R X (ch R u.symm) = -opc R X (ch R u) := by
  simp only [Hurewicz.pathClass_symm, opc_ch]
  rfl

lemma opc_cast {x y x' y' : X} (u : Path x y) (hx : x' = x) (hy : y' = y) :
    opc R X (ch R (u.cast hx hy)) = opc R X (ch R u) := by
  cases hx
  cases hy
  rfl

lemma opc_refl (x : X) : opc R X (ch R (Path.refl x)) = 0 := by
  simp only [Hurewicz.pathClass_refl, opc_ch]
  rfl

variable (R X) in
/-- The embedding of homology into the quotient of the chains by the boundaries. -/
def toOpc : H1 R X →ₗ[R]
    (singularComplex R X).opcycles 1 := ((singularComplex R X).homologyι 1).hom

lemma toOpc_kap (w : Zc R X) : toOpc R X (kap R X w) = opc R X w.1 := by
  have e := (singularComplex R X).homology_π_ι 1
  rw [kap_apply]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) _).trans
    (congrArg _ (iCycles_cyc _ _))

lemma toOpc_injective : Function.Injective (toOpc R X) := by
  have hm : Mono ((singularComplex R X).homologyι 1) := inferInstance
  exact (ModuleCat.mono_iff_injective ((singularComplex R X).homologyι 1)).1 hm

lemma kap_eq_zero_iff (w : Zc R X) : kap R X w = 0 ↔ opc R X w.1 = 0 := by
  rw [← toOpc_kap]
  exact (map_eq_zero_iff (toOpc R X) toOpc_injective).symm

lemma kap_trans {x y z : X} (u : Path x y) (v : Path y z)
    (hz : ch R (u.trans v) - ch R u - ch R v ∈ Zc R X) : kap R X ⟨_, hz⟩ = 0 := by
  rw [kap_eq_zero_iff, map_sub, map_sub, opc_trans, add_sub_cancel_left, sub_self]

lemma kap_homotopic {x y : X} (u v : Path x y) (hz : ch R u - ch R v ∈ Zc R X)
    (huv : u.Homotopic v) : kap R X ⟨_, hz⟩ = 0 := by
  refine (kap_eq_zero_iff _).2 ?_
  rw [map_sub, opc_homotopic huv, sub_self]

section Naturality

variable {Y : Type} [TopologicalSpace Y] (g : C(X, Y))

/-- The map of singular complexes that a continuous map induces. -/
abbrev cmap :
    singularComplex R X ⟶ singularComplex R Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g)) (ModuleCat.of R R)

lemma H1map_eq (c : H1 R X) :
    H1map R g c = (HomologicalComplex.homologyMap (cmap (R := R) g) 1).hom c := rfl

lemma kap_natural (w : Zc R X) (hw : pmap R g w.1 ∈ Zc R Y) :
    H1map R g (kap R X w) = kap R Y ⟨_, hw⟩ := by
  -- Naturality holds already modulo boundaries, where it can be tested on a single path.
  have square : (HomologicalComplex.opcyclesMap (cmap (R := R) g) 1).hom ∘ₗ opc R X =
      opc R Y ∘ₗ pmap R g := by
    refine Finsupp.lhom_ext fun ⟨x, y, u⟩ s => ?_
    have hu : pmap R g (Finsupp.single ⟨x, y, u⟩ 1) = ch R (u.map g.continuous) :=
      Finsupp.mapDomain_single
    have hn := Hurewicz.pathClass_opcyclesMap (ModuleCat.of R R) g u
    rw [← mul_one s, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [LinearMap.comp_apply, map_smul]
    congr 1
    rw [hu]
    exact (congrArg _ (opc_ch u)).trans <|
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hn) 1).trans (opc_ch _).symm
  have nat := HomologicalComplex.homologyι_naturality (cmap (R := R) g) 1
  apply toOpc_injective
  rw [toOpc_kap, H1map_eq]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom nat) _).trans ?_
  exact (congrArg _ (toOpc_kap w)).trans (LinearMap.congr_fun square w.1)

end Naturality

end Singular

open Singular

namespace Loops

variable {R : Type} [Ring R]
  {X : Type} [TopologicalSpace X]

lemma bd_ch {x y : X} (u : Path x y) :
    bd R X (ch R u) = Finsupp.single y 1 - Finsupp.single x 1 := by
  simp [bd, ch, pth]

lemma loop_mem {x : X} (u : Path x x) : ch R u ∈ Zc R X := by
  rw [Zc, LinearMap.mem_ker, bd_ch, sub_self]

lemma pmap_ch {Y : Type} [TopologicalSpace Y] (g : C(X, Y)) {x y : X} (u : Path x y) :
    pmap R g (ch R u) = ch R (u.map g.continuous) := by
  exact Finsupp.mapDomain_single

end Loops

open Loops

section Classes

variable (R : Type) [Ring R]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The element of `H₁(X; R)` represented by a loop. -/
def cls {x : X} (u : Path x x) : H1 R X := kap R X ⟨ch R u, loop_mem u⟩

lemma toOpc_cls {x : X} (u : Path x x) : toOpc R X (cls R u) = opc R X (ch R u) :=
  toOpc_kap ⟨ch R u, loop_mem u⟩

lemma cls_trans {x : X} (u v : Path x x) : cls R (u.trans v) = cls R u + cls R v := by
  refine toOpc_injective ?_
  rw [map_add]
  simp only [toOpc_cls, opc_trans]

lemma cls_homotopic {x : X} {u v : Path x x} (huv : u.Homotopic v) : cls R u = cls R v :=
  toOpc_injective <|
    (toOpc_cls R u).trans <| (opc_homotopic huv).trans (toOpc_cls R v).symm

lemma cls_refl (x : X) : cls R (Path.refl x) = 0 := by
  refine toOpc_injective ?_
  rw [map_zero, toOpc_cls, opc_refl]

private lemma joined_out (x : X) :
    Joined (Quotient.mk (pathSetoid X) x).out x := by
  have h := Quotient.mk_out (s := pathSetoid X) x
  exact h

/-- First homology is spanned by the classes of loops. -/
theorem cls_span :
    Submodule.span R (range fun q : Σ x : X, Path x x => cls R q.2) = ⊤ := by
  -- it is enough that a submodule containing all classes of loops is everything
  suffices key : ∀ N : Submodule R (H1 R X),
      (∀ (x : X) (u : Path x x), cls R u ∈ N) → N = ⊤ by
    exact key _ fun x u => Submodule.subset_span ⟨⟨x, u⟩, rfl⟩
  intro N hN
  -- morphisms out of the chains may be prescribed on simplices, and are determined there
  have freeExt (n : ℕ) (M : ModuleCat.{0} R) (φ : singularSet X _⦋n⦌ → M) :
      ∃ F : (singularComplex R X).X n ⟶ M, ∀ s, F.hom (gen R s) = φ s := by
    let k : singularSet X _⦋n⦌ → (ModuleCat.of R R ⟶ M) := fun s =>
      ModuleCat.ofHom (Y := M) (LinearMap.toSpanSingleton R M (φ s))
    refine ⟨Limits.Cofan.IsColimit.desc
      ((singularSet X).isColimitChainComplexXCofan (ModuleCat.of R R) n) k, fun s => ?_⟩
    have h := Limits.Cofan.IsColimit.fac
      ((singularSet X).isColimitChainComplexXCofan (ModuleCat.of R R) n) k s
    exact (congrArg (fun j => j.hom (1 : R)) h).trans (one_smul R (φ s))
  have genExt {n : ℕ} {M : ModuleCat.{0} R} {F G : (singularComplex R X).X n ⟶ M}
      (h : ∀ s : singularSet X _⦋n⦌, F.hom (gen R s) = G.hom (gen R s)) : F = G := by
    refine SSet.chainComplex_hom_ext fun s => ?_
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact h s
  -- each path component has a chosen point; `tail x` runs from there to `x`
  let tail (x : X) := (joined_out x).somePath
  have same_out (w : Pth X) : (Quotient.mk (pathSetoid X) w.1).out =
      (Quotient.mk (pathSetoid X) w.2.1).out := by
    have h : Quotient.mk (pathSetoid X) w.1 = Quotient.mk (pathSetoid X) w.2.1 :=
      Quotient.sound ⟨w.2.2⟩
    exact congrArg Quotient.out h
  let lasso (w : Pth X) :
      Path (Quotient.mk (pathSetoid X) w.1).out (Quotient.mk (pathSetoid X) w.1).out :=
    ((tail w.1).trans w.2.2).trans ((tail w.2.1).symm.cast rfl (same_out w))
  -- `L` sends a `1`-simplex to the class of its lasso, `T` sends a point to its tail
  obtain ⟨L, hL⟩ := freeExt 1 (H1 R X) fun s => cls R (lasso (pth1 X s))
  obtain ⟨T, hT⟩ := freeExt 0 ((singularComplex R X).opcycles 1) fun s =>
    opc R X (ch R (tail (TopCat.toSSetObj₀Equiv s)))
  have T_gen (x : X) : T.hom (gen R (sim0 x)) = opc R X (ch R (tail x)) := by
    rw [hT, Equiv.apply_symm_apply]
  -- every value of `L` lies in `N`
  have L_mem (m : (singularComplex R X).X 1) : L.hom m ∈ N := by
    have e : L ≫ ModuleCat.ofHom (X := H1 R X) N.mkQ = 0 := by
      refine genExt fun s => ?_
      change N.mkQ (L.hom (gen R s)) = 0
      rw [hL]
      exact (Submodule.Quotient.mk_eq_zero N).2 (hN _ _)
    exact (Submodule.Quotient.mk_eq_zero N).1
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) m)
  have proj_gen (w : Pth X) :
      ((singularComplex R X).pOpcycles 1).hom (gen R (sim1 w)) = opc R X (ch R w.2.2) := by
    have e := congrArg (fun m => ((singularComplex R X).pOpcycles 1).hom m)
      (c1_ch (R := R) w.2.2)
    exact e.symm
  -- modulo boundaries, a path and its lasso differ by the tails of the end points
  have path_case (w : Pth X) : toOpc R X (cls R (lasso w)) =
      ((singularComplex R X).pOpcycles 1).hom (gen R (sim1 w)) -
        T.hom (((singularComplex R X).d 1 0).hom (gen R (sim1 w))) := by
    rw [toOpc_cls, proj_gen, d_sim1, map_sub, T_gen, T_gen]
    simp only [lasso, opc_trans, opc_cast, opc_symm]
    abel
  have L_proj : L ≫ (singularComplex R X).homologyι 1 =
      (singularComplex R X).pOpcycles 1 - (singularComplex R X).d 1 0 ≫ T := by
    refine genExt fun s => ?_
    have e := path_case (pth1 X s)
    rw [sim1_pth1 X s] at e
    exact (congrArg (toOpc R X) (hL s)).trans e
  -- on a cycle the correction vanishes
  have on_cycles :
      (singularComplex R X).iCycles 1 ≫ L ≫ (singularComplex R X).homologyι 1 =
        (singularComplex R X).iCycles 1 ≫ (singularComplex R X).pOpcycles 1 := by
    rw [L_proj]
    simp only [sub_zero, Limits.zero_comp, Preadditive.comp_sub,
      HomologicalComplex.iCycles_d_assoc]
  have onto := (ModuleCat.epi_iff_surjective
    ((singularComplex R X).homologyπ 1)).1 inferInstance
  refine Submodule.eq_top_iff'.2 fun c => ?_
  obtain ⟨v, rfl⟩ := onto c
  have hv : L.hom (((singularComplex R X).iCycles 1).hom v) =
      ((singularComplex R X).homologyπ 1).hom v := by
    have e := (singularComplex R X).homology_π_ι 1
    refine toOpc_injective (R := R) (X := X) ?_
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom on_cycles) v).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) v).symm
  have mem := L_mem (((singularComplex R X).iCycles 1).hom v)
  rw [hv] at mem
  exact mem

end Classes

section Functoriality

variable (R : Type) [Ring R]
  {X Y Z : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The induced map takes the class of a loop to that of its image. -/
theorem H1map_cls (g : C(X, Y)) {x : X}
    (u : Path x x) :
    H1map R g (cls R u) =
      cls R (u.map g.continuous) := by
  have e := pmap_ch (R := R) g u
  have hm : pmap R g (ch R u) ∈ Zc R Y := by
    rw [e]
    exact loop_mem _
  calc H1map R g (cls R u)
      = kap R Y ⟨pmap R g (ch R u), hm⟩ := kap_natural g ⟨ch R u, loop_mem u⟩ hm
    _ = cls R (u.map g.continuous) := congrArg (kap R Y) (Subtype.ext e)

/-- A version of `H1map_cls` in which the image loop is recognised by its values. -/
theorem H1map_cls' (g : C(X, Y)) {x : X} {y : Y}
    (u : Path x x) (v : Path y y)
    (huv : ∀ t, g (u t) = v t) :
    H1map R g (cls R u) = cls R v := by
  obtain rfl : g x = y := by simpa using huv 0
  have e : u.map g.continuous = v := Path.ext (funext huv)
  exact (H1map_cls R g u).trans (congrArg (cls R) e)

/-- A linear map out of first homology is determined by its values on classes of loops. -/
theorem H1_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f g : H1 R X →ₗ[R] M}
    (hfg : ∀ (x : X) (u : Path x x), f (cls R u) = g (cls R u)) :
    f = g := by
  refine LinearMap.ext_on_range (cls_span R (X := X)) ?_
  exact fun q => hfg q.1 q.2

lemma H1map_id : H1map R (ContinuousMap.id X) = LinearMap.id := by
  refine H1_ext R fun _ u => ?_
  exact H1map_cls' R _ u u fun _ => rfl

lemma H1map_comp (k : C(Y, Z))
    (g : C(X, Y)) :
    H1map R (k.comp g) =
      H1map R k ∘ₗ H1map R g := by
  refine H1_ext R fun x u => ?_
  calc H1map R (k.comp g) (cls R u)
      = cls R ((u.map g.continuous).map k.continuous) :=
        H1map_cls' R (k.comp g) u _ fun _ => rfl
    _ = H1map R k (H1map R g (cls R u)) := by
        rw [H1map_cls R g, H1map_cls R k]

lemma H1map_apply_apply (k : C(Y, Z))
    (g : C(X, Y)) (c : H1 R X) :
    H1map R k (H1map R g c) = H1map R (k.comp g) c := by
  rw [H1map_comp, LinearMap.comp_apply]

/-- Constant maps induce zero on first homology. -/
theorem H1map_const (y : Y) :
    H1map R (ContinuousMap.const X y) = 0 := by
  have onLoops : ∀ (x : X) (u : Path x x),
      H1map R (ContinuousMap.const X y) (cls R u) = 0 := by
    intro x u
    rw [H1map_cls' R (ContinuousMap.const X y) u (Path.refl y) (fun _ => rfl), cls_refl]
  refine H1_ext R ?_
  exact onLoops

/-- The map induced on first homology depends only on the homotopy class. -/
theorem H1map_eq_of_homotopic {f g : C(X, Y)}
    (hfg : f.Homotopic g) :
    H1map R f = H1map R g := by
  obtain ⟨H⟩ := hfg
  exact congrArg ModuleCat.Hom.hom
    (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (f := TopCat.ofHom f)
      (g := TopCat.ofHom g) (C := ModuleCat.{0} R) H _ 1)

/-- If `g ∘ f` is homotopic to the identity, then `f` is injective on first homology. -/
lemma H1map_injective {f : C(X, Y)} {g : C(Y, X)}
    (hgf : (g.comp f).Homotopic (ContinuousMap.id X)) :
    (H1map R f : H1 R X → H1 R Y).Injective := by
  have e : H1map R g ∘ₗ H1map R f = LinearMap.id := by
    rw [← H1map_comp, H1map_eq_of_homotopic R hgf, H1map_id]
  have inv : Function.LeftInverse (H1map R g) (H1map R f) :=
    fun c => LinearMap.congr_fun e c
  exact inv.injective

/-- A homotopy equivalence induces an isomorphism on first homology. -/
def H1equivOfHomotopyEquiv
    (E : ContinuousMap.HomotopyEquiv X Y) :
    H1 R X ≃ₗ[R] H1 R Y :=
  LinearEquiv.ofLinearMap
    (H1map R E.toFun)
    (H1map R E.invFun)
    (by
      rw [← H1map_comp, H1map_eq_of_homotopic R E.right_inv]
      exact H1map_id R)
    (by
      rw [← H1map_comp, H1map_eq_of_homotopic R E.left_inv]
      exact H1map_id R)

/-- A homeomorphism induces an isomorphism on first homology. -/
def H1equiv (φ : X ≃ₜ Y) :
    H1 R X ≃ₗ[R] H1 R Y :=
  LinearEquiv.ofLinearMap
    (H1map R (φ : C(X, Y)))
    (H1map R (φ.symm : C(Y, X)))
    (by
      rw [← H1map_comp, Homeomorph.toContinuousMap_comp_symm]
      exact H1map_id R)
    (by
      rw [← H1map_comp, Homeomorph.symm_comp_toContinuousMap]
      exact H1map_id R)

lemma H1equiv_cls (φ : X ≃ₜ Y) {x : X}
    (u : Path x x) :
    H1equiv R φ (cls R u) =
      cls R (u.map φ.continuous) := by
  exact H1map_cls R (φ : C(X, Y)) u

/-- The first homology of a contractible space vanishes. -/
theorem H1_subsingleton [ContractibleSpace X] :
    Subsingleton (H1 R X) := by
  obtain ⟨x, hx⟩ := id_nullhomotopic X
  have e := H1map_eq_of_homotopic R hx
  rw [H1map_id, H1map_const] at e
  have vanish : ∀ c : H1 R X, c = 0 := fun c => LinearMap.congr_fun e c
  exact ⟨fun c d => (vanish c).trans (vanish d).symm⟩

/-- The standard loop of the circle: one anticlockwise turn starting at `1`. -/
def circPath :
    Path (1 : Circle) 1 :=
  ⟨⟨fun t => Circle.exp (2 * Real.pi * t), by fun_prop⟩,
    by simp, by simp⟩

/-- The homology class of a map from the circle, that is, of a loop without base point. -/
def clsMap (g : C(Circle, X)) :
    H1 R X :=
  H1map R g (cls R circPath)

lemma clsMap_eq (g : C(Circle, X)) :
    clsMap R g =
      cls R (circPath.map g.continuous) := by
  rw [clsMap, H1map_cls]

lemma H1map_clsMap (k : C(X, Y))
    (g : C(Circle, X)) :
    H1map R k (clsMap R g) =
      clsMap R (k.comp g) := by
  exact H1map_apply_apply R k g _

end Functoriality

section Sum

variable (R : Type) [Ring R]
  (X Y : Type)
  [TopologicalSpace X] [TopologicalSpace Y]

/-- The left summand as a subspace of the disjoint union. -/
def inl : C(X, X ⊕ Y) where
  toFun := Sum.inl
  continuous_toFun := continuous_inl

/-- The right summand as a subspace of the disjoint union. -/
def inr : C(Y, X ⊕ Y) where
  toFun := Sum.inr
  continuous_toFun := continuous_inr

variable {X Y}

private lemma eq_zero_of_sum_eq_zero
    {c : H1 R X} {d : H1 R Y}
    (hcd : H1map R (inl X Y) c + H1map R (inr X Y) d = 0) :
    c = 0 ∧ d = 0 := by
  -- collapse the other summand to a point, provided there is a point to collapse it to
  constructor
  · cases isEmpty_or_nonempty X with
    | inl hX =>
      have e : (LinearMap.id : H1 R X →ₗ[R] H1 R X) = 0 :=
        H1_ext R fun x => (hX.false x).elim
      exact LinearMap.congr_fun e c
    | inr hX =>
      obtain ⟨x⟩ := hX
      let q : C(X ⊕ Y, X) := ⟨Sum.elim id fun _ => x, continuous_id.sumElim continuous_const⟩
      have hl : q.comp (inl X Y) = ContinuousMap.id X := rfl
      have hr : q.comp (inr X Y) = ContinuousMap.const Y x := rfl
      have e := congrArg (H1map R q) hcd
      rw [map_add, map_zero, H1map_apply_apply, H1map_apply_apply, hl, hr] at e
      simpa [H1map_id, H1map_const] using e
  · cases isEmpty_or_nonempty Y with
    | inl hY =>
      have e : (LinearMap.id : H1 R Y →ₗ[R] H1 R Y) = 0 :=
        H1_ext R fun y => (hY.false y).elim
      exact LinearMap.congr_fun e d
    | inr hY =>
      obtain ⟨y⟩ := hY
      let q : C(X ⊕ Y, Y) := ⟨Sum.elim (fun _ => y) id, continuous_const.sumElim continuous_id⟩
      have hl : q.comp (inl X Y) = ContinuousMap.const X y := rfl
      have hr : q.comp (inr X Y) = ContinuousMap.id Y := rfl
      have e := congrArg (H1map R q) hcd
      rw [map_add, map_zero, H1map_apply_apply, H1map_apply_apply, hl, hr] at e
      simpa [H1map_id, H1map_const] using e

private lemma cls_mem_range_sum {z : X ⊕ Y}
    (u : Path z z) :
    cls R u ∈
      LinearMap.range ((H1map R (inl X Y)).coprod (H1map R (inr X Y))) := by
  -- by connectedness the loop never changes summand
  have side : ∀ t, (u t).isLeft = z.isLeft := fun t => by
    have e : (u t).isLeft = (u 0).isLeft :=
      PreconnectedSpace.constant inferInstance
        (continuous_isLeft.comp u.continuous)
    rwa [u.source] at e
  cases z with
  | inl x =>
    let q : C(X ⊕ Y, X) := ⟨Sum.elim id fun _ => x, continuous_id.sumElim continuous_const⟩
    have e : H1map R (inl X Y) (cls R (u.map q.continuous)) = cls R u := by
      refine H1map_cls' R (inl X Y) _ u fun t => ?_
      obtain ⟨w, hw⟩ := Sum.isLeft_iff.1 (side t)
      change Sum.inl (q (u t)) = u t
      rw [hw]; rfl
    refine ⟨⟨cls R (u.map q.continuous), 0⟩, ?_⟩
    simp only [map_zero, add_zero, LinearMap.coprod_apply]
    exact e
  | inr y =>
    let q : C(X ⊕ Y, Y) := ⟨Sum.elim (fun _ => y) id, continuous_const.sumElim continuous_id⟩
    have e : H1map R (inr X Y) (cls R (u.map q.continuous)) = cls R u := by
      refine H1map_cls' R (inr X Y) _ u fun t => ?_
      obtain ⟨w, hw⟩ : ∃ w, u t = Sum.inr w := by simpa [Sum.isRight_iff] using side t
      change Sum.inr (q (u t)) = u t
      rw [hw]; rfl
    refine ⟨⟨0, cls R (u.map q.continuous)⟩, ?_⟩
    simp only [map_zero, zero_add, LinearMap.coprod_apply]
    exact e

variable (X Y) in
/-- First homology turns disjoint unions into products. -/
def sumEquiv :
    (H1 R X × H1 R Y) ≃ₗ[R] H1 R (X ⊕ Y) :=
  LinearEquiv.ofBijective
    ((H1map R (inl X Y)).coprod (H1map R (inr X Y)))
    (by
      refine ⟨?_, ?_⟩
      · refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
        exact Prod.ext_iff.2 (eq_zero_of_sum_eq_zero R hq)
      · refine LinearMap.range_eq_top.1 (eq_top_iff.2 ?_)
        refine le_trans (cls_span R (X := X ⊕ Y)).ge (Submodule.span_le.2 ?_)
        rintro _ ⟨⟨z, u⟩, rfl⟩
        exact cls_mem_range_sum R u)

end Sum

/-- A function on the paths of `X` with values in `A` that turns concatenation into addition and
takes equal values on homotopic paths. -/
structure Coc (A : Type) [Add A]
    (X : Type) [TopologicalSpace X] where
  /-- The underlying function on paths. -/
  toFun : ∀ {x y : X}, Path x y → A
  map_trans : ∀ {x y z : X} (u : Path x y) (v : Path y z),
    toFun (u.trans v) = toFun u + toFun v
  map_homotopic : ∀ {x y : X} {u v : Path x y},
    u.Homotopic v → toFun u = toFun v

section Coc

variable {A : Type} [Add A]
  {X Y : Type}
  [TopologicalSpace X] [TopologicalSpace Y]

/-- Evaluation of a cocycle at a path. -/
def ev (c : Coc A X) {x y : X}
    (u : Path x y) : A :=
  c.toFun u

/-- The pullback of a cocycle along a continuous map. -/
def pull (g : C(X, Y))
    (c : Coc A Y) : Coc A X where
  toFun u := c.toFun (u.map g.continuous)
  map_trans u v := by
    rw [Path.map_trans]
    exact c.map_trans _ _
  map_homotopic huv := by
    exact c.map_homotopic (huv.map g)

lemma ev_pull (g : C(X, Y)) (c : Coc A Y)
    {x y : X} (u : Path x y) :
    ev (pull g c) u =
      ev c (u.map g.continuous) := rfl

end Coc

namespace Pairing

variable {R : Type} [Ring R]
  {X : Type} [TopologicalSpace X]

lemma ev_congr (c : Coc R X) {x y x' y' : X}
    (u : Path x y) (v : Path x' y')
    (huv : ∀ t, u t = v t) :
    ev c u = ev c v := by
  obtain rfl : x = x' := by simpa using huv 0
  obtain rfl : y = y' := by simpa using huv 1
  have e : u = v := Path.ext (funext huv)
  exact congrArg (ev c) e

lemma ev_sim1 (c : Coc R X) {x y : X}
    (u : Path x y) :
    ev c (pth1 X (sim1 (pth u))).2.2 =
      ev c u := by
  have e := Hurewicz.simplexPath_pathSimplex_apply u
  exact ev_congr c _ u e

/-- The alternating sum of the values on the three edges of a singular triangle is zero. -/
lemma tri (c : Coc R X)
    (s : singularSet X _⦋2⦌) :
    ev c (pth1 X ((singularSet X).δ 0 s)).2.2 -
        ev c (pth1 X ((singularSet X).δ 1 s)).2.2 +
      ev c (pth1 X ((singularSet X).δ 2 s)).2.2 = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, sim2 t = s := ⟨_, Equiv.symm_apply_apply _ s⟩
  -- two edges in succession are homotopic to the third
  have sides := c.map_homotopic (Hurewicz.edgePath_homotopic.map t)
  rw [Path.map_trans, c.map_trans] at sides
  have face (i j k : Fin 3) (hj : Fin.succAbove i 0 = j) (hk : Fin.succAbove i 1 = k) :
      ev c (pth1 X ((singularSet X).δ i (sim2 t))).2.2 =
        ev c ((Hurewicz.edgePath i j k hj hk).map t.continuous) :=
    ev_congr c _ _ fun _ => rfl
  rw [face 0 1 2 rfl rfl, face 1 0 2 rfl rfl, face 2 0 1 rfl rfl]
  simp only [ev, ← sides]
  abel

variable (R X) in
/-- The singular `1`-cochain that a cocycle of paths defines. -/
def Phi (c : Coc R X) :
    (singularComplex R X).X 1 ⟶ ModuleCat.of R R :=
  Limits.Cofan.IsColimit.desc
    ((singularSet X).isColimitChainComplexXCofan _ 1)
    fun s => ModuleCat.ofHom (LinearMap.toSpanSingleton R R (ev c (pth1 X s).2.2))

lemma Phi_gen (c : Coc R X)
    (s : singularSet X _⦋1⦌) :
    (Phi R X c).hom (gen R s) =
      ev c (pth1 X s).2.2 := by
  have e := Limits.Cofan.IsColimit.fac
    ((singularSet X).isColimitChainComplexXCofan
      (ModuleCat.of R R) 1)
    (fun s' => ModuleCat.ofHom (LinearMap.toSpanSingleton R R (ev c (pth1 X s').2.2))) s
  exact (congrArg (fun k => k.hom (1 : R)) e).trans (one_smul R _)

lemma d_Phi (c : Coc R X) :
    (singularComplex R X).d 2 1 ≫
      Phi R X c = 0 := by
  refine SSet.chainComplex_hom_ext fun s =>
    ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  have e₀ := Phi_gen c ((singularSet X).δ 0 s)
  have e₁ := Phi_gen c ((singularSet X).δ 1 s)
  have e₂ := Phi_gen c ((singularSet X).δ 2 s)
  rw [reassoc_of% Hurewicz.ι_d_two (ModuleCat.of R R) s]
  simp only [Limits.comp_zero, Preadditive.sub_comp, Preadditive.add_comp,
    ModuleCat.hom_comp, ModuleCat.hom_zero, ModuleCat.hom_sub, ModuleCat.hom_add,
    LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.sub_apply, LinearMap.add_apply]
  exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) e₀ e₁) e₂).trans (tri c s)

end Pairing

section Pair

variable (R : Type) [Ring R]
  {X : Type} [TopologicalSpace X]

/-- A cocycle of paths induces this linear form on `H₁`. -/
def pair (c : Coc R X) :
    H1 R X →ₗ[R] R :=
  ((singularComplex R X).descOpcycles (Pairing.Phi R X c) 2
    (ChainComplex.prev ℕ 1) (Pairing.d_Phi c)).hom ∘ₗ toOpc R X

/-- To evaluate the form on the class of a cycle of paths, apply the cochain to the underlying
singular chain. -/
lemma pair_kap (c : Coc R X)
    (w : Zc R X) :
    pair R c (kap R X w) =
      (Pairing.Phi R X c).hom (c1 R X w.1) := by
  have e := (singularComplex R X).p_descOpcycles (Pairing.Phi R X c) 2
    (ChainComplex.prev ℕ 1) (Pairing.d_Phi c)
  rw [pair, LinearMap.comp_apply]
  rw [toOpc_kap]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) (c1 R X w.1)

theorem pair_cls (c : Coc R X) {x : X}
    (u : Path x x) :
    pair R c (cls R u) = ev c u := by
  rw [cls, pair_kap, c1_ch]
  exact (Pairing.Phi_gen c _).trans (Pairing.ev_sim1 c u)

end Pair

namespace Winding

open Real

/-- The principal argument, used as the preferred angle of a point on the circle. -/
def ang (p : Circle) : ℝ :=
  Complex.arg p

lemma exp_ang (p : Circle) :
    Circle.exp (ang p) = p :=
  Circle.exp_arg _

variable {p q r : Circle}

/-- The real-valued lift of a path in the circle, with prescribed initial angle `a`. -/
def lift (u : Path p q) (a : ℝ)
    (ha : Circle.exp a = p) :
    C(unitInterval, ℝ) :=
  Circle.isCoveringMap_exp.liftPath u a
    (u.source.trans ha.symm)

lemma exp_lift (u : Path p q) (a : ℝ)
    (ha : Circle.exp a = p) (t : unitInterval) :
    Circle.exp (lift u a ha t) = u t := by
  have e := Circle.isCoveringMap_exp.liftPath_lifts u a (u.source.trans ha.symm)
  exact congrFun e t

/-- The total change of angle along a path does not depend on the lift. -/
lemma displacement_eq (u : Path p q)
    {f g : unitInterval → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfu : ∀ t, Circle.exp (f t) = u t)
    (hgu : ∀ t, Circle.exp (g t) = u t) :
    f 1 - f 0 = g 1 - g 0 := by
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq hf hg fun t => (hfu t).trans (hgu t).symm
  have e₀ := hm 0
  have e₁ := hm 1
  linarith

/-- The integer winding number of a path, measured relative to the preferred angles of its
end points. -/
def wn (u : Path p q) : ℤ :=
  round ((lift u (ang p) (exp_ang p) 1 - ang q) / (2 * π))

lemma lift_sub_ang (u : Path p q) :
    lift u (ang p) (exp_ang p) 1 - ang q =
      wn u * (2 * π) := by
  have same : Circle.exp (lift u (ang p) (exp_ang p) 1) = Circle.exp (ang q) := by
    rw [exp_lift, u.target, exp_ang]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 same
  have e : lift u (ang p) (exp_ang p) 1 - ang q = m * (2 * π) := by linarith
  rw [wn, e, mul_div_cancel_right₀ _ Real.two_pi_pos.ne', round_intCast]

/-- Every lift computes the winding number, after correcting for the angles at the ends. -/
lemma sub_eq_wn (u : Path p q)
    {ℓ : unitInterval → ℝ} (hc : Continuous ℓ)
    (hu : ∀ t, Circle.exp (ℓ t) = u t) :
    ℓ 1 - ℓ 0 =
      wn u * (2 * π) + (ang q - ang p) := by
  have e₀ : lift u (ang p) (exp_ang p) 0 = ang p :=
    Circle.isCoveringMap_exp.liftPath_zero ..
  have e := displacement_eq u hc (lift u (ang p) (exp_ang p)).continuous hu
    (exp_lift u (ang p) (exp_ang p))
  have e₁ := lift_sub_ang u
  linarith

lemma wn_eq (u : Path p q)
    {ℓ : unitInterval → ℝ} (hc : Continuous ℓ)
    (hu : ∀ t, Circle.exp (ℓ t) = u t) {m : ℤ}
    (hm : ℓ 1 - ℓ 0 = m * (2 * π) + (ang q - ang p)) :
    wn u = m := by
  have e := sub_eq_wn u hc hu
  have scaled : (wn u : ℝ) * (2 * π) = (m : ℝ) * (2 * π) := by linarith
  have cast : (wn u : ℝ) = (m : ℝ) := mul_right_cancel₀ Real.two_pi_pos.ne' scaled
  exact_mod_cast cast

lemma wn_trans (u : Path p q)
    (v : Path q r) :
    wn (u.trans v) = wn u + wn v := by
  have mid : Circle.exp (lift u (ang p) (exp_ang p) 1) = q := by
    rw [exp_lift, u.target]
  -- lift the second path from where the lift of the first one ends
  let U : Path (ang p) (lift u (ang p) (exp_ang p) 1) :=
    ⟨lift u (ang p) (exp_ang p), Circle.isCoveringMap_exp.liftPath_zero .., rfl⟩
  let V : Path (lift u (ang p) (exp_ang p) 1) (lift v _ mid 1) :=
    ⟨lift v _ mid, Circle.isCoveringMap_exp.liftPath_zero .., rfl⟩
  refine wn_eq _ (U.trans V).continuous (fun t => ?_) ?_
  · simp only [Path.trans_apply]
    split_ifs
    · exact exp_lift u _ (exp_ang p) _
    · exact exp_lift v _ mid _
  · have eV := sub_eq_wn v V.continuous (exp_lift v _ mid)
    rw [V.source, V.target] at eV
    have eU := lift_sub_ang u
    rw [Path.source, Path.target]
    push_cast
    linarith

lemma wn_homotopic {u v : Path p q}
    (huv : u.Homotopic v) :
    wn u = wn v := by
  have e : lift u (ang p) (exp_ang p) 1 = lift v (ang p) (exp_ang p) 1 :=
    Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel huv (ang p)
      (u.source.trans (exp_ang p).symm) (v.source.trans (exp_ang p).symm)
  rw [wn, wn, e]

lemma wn_circPath :
    wn circPath = 1 := by
  refine wn_eq circPath (ℓ := fun t => 2 * π * t) (by fun_prop) (fun _ => rfl) ?_
  simp

end Winding

section Circle

open Winding

variable (R : Type) [CommRing R]

/-- The cocycle of paths in the circle given by winding numbers, with values in `R`. -/
def windR : Coc R Circle where
  toFun u := (wn u : R)
  map_trans u v := by rw [wn_trans u v, Int.cast_add]
  map_homotopic huv := by rw [wn_homotopic huv]

lemma ev_windR {p q : Circle}
    (u : Path p q) :
    ev (windR R) u = (wn u : R) := rfl

lemma ev_windR_circPath :
    ev (windR R) circPath = 1 := by
  simp [ev_windR, wn_circPath]

/-- The degree on `H₁(S¹; R)`: the linear form induced by winding numbers. -/
def circleDeg :
    H1 R Circle →ₗ[R] R :=
  pair R (windR R)

lemma circleDeg_cls {p : Circle}
    (u : Path p p) :
    circleDeg R (cls R u) = (wn u : R) :=
  pair_cls R (windR R) u

lemma circleDeg_circPath :
    circleDeg R (cls R circPath) = 1 :=
  (pair_cls R (windR R) circPath).trans (ev_windR_circPath R)

/-- Our class of a loop agrees with its image under the Hurewicz map. -/
lemma cls_eq_loopClass
    {X : Type} [TopologicalSpace X] {x : X}
    (u : Path x x) :
    cls R u =
      Hurewicz.loopClass (A₀ := ModuleCat.of R R) (LinearEquiv.refl R R) x
        (Additive.ofMul
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u))) := by
  have e := Hurewicz.homologyι_loopClass_mk (A₀ := ModuleCat.of R R) (LinearEquiv.refl R R) u
  apply toOpc_injective
  rw [toOpc_cls, opc_ch]
  exact e.symm

/-- The identification of `H₁(S¹; R)` with `R`. -/
def circleEquiv :
    H1 R Circle ≃ₗ[R] R :=
  Hurewicz.circleHomologyOneEquiv
    (A₀ := ModuleCat.of R R) (LinearEquiv.refl R R)

theorem circleEquiv_apply (c : H1 R Circle) :
    circleEquiv R c =
      circleDeg R c := by
  have e : (circleEquiv R).toLinearMap = circleDeg R := by
    refine H1_ext R fun p u => ?_
    have turn := sub_eq_wn u (lift u (ang p) (exp_ang p)).continuous (exp_lift u _ _)
    have deg : Circle.fundamentalGroupEquiv p
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u)) =
          Multiplicative.ofAdd (wn u) :=
      (Circle.fundamentalGroupEquiv_apply_eq_iff u
        (lift u (ang p) (exp_ang p)) (exp_lift u _ _) _).2 (by linarith [turn])
    rw [LinearEquiv.coe_coe, circleDeg_cls, cls_eq_loopClass]
    refine (Hurewicz.circleHomologyOneEquiv_loopClass _ p _).trans ?_
    rw [deg, toAdd_ofAdd]
  exact LinearMap.congr_fun e c

theorem circleEquiv_circPath :
    circleEquiv R (cls R circPath) = 1 :=
  (circleEquiv_apply R _).trans (circleDeg_circPath R)

lemma circleEquiv_smul_circPath (c : H1 R Circle) :
    circleEquiv R c • cls R circPath = c := by
  apply (circleEquiv R).injective
  rw [map_smul, circleEquiv_circPath, smul_eq_mul, mul_one]

/-- The self-map `z ↦ zᵐ` of the circle. -/
abbrev powMap (m : ℤ) :
    C(Circle, Circle) :=
  Circle.zpowMap m

/-- On `H₁(S¹; R)` the map `z ↦ zᵐ` acts as multiplication by `m`. -/
theorem H1map_powMap (m : ℤ)
    (c : H1 R Circle) :
    H1map R (powMap m) c = m • c :=
  Hurewicz.circle_zpow_map
    (A₀ := ModuleCat.of R R) (LinearEquiv.refl R R) m c

/-- The loop at `1` in the circle with `m` turns. -/
def powPath (m : ℤ) :
    Path (1 : Circle) 1 :=
  (Circle.loop 0 m).cast
    Circle.exp_zero.symm Circle.exp_zero.symm

lemma circleEquiv_powPath (m : ℤ) :
    circleEquiv R (cls R (powPath m)) = m := by
  have e : wn (powPath m) = m :=
    wn_eq _ (ℓ := fun t => 0 + m * t * (2 * Real.pi)) (by fun_prop) (fun _ => rfl) (by simp)
  rw [circleEquiv_apply, circleDeg_cls, e]

end Circle

/-- The two-dimensional torus `S¹ × S¹`. -/
abbrev Torus : Type :=
  Circle × Circle

/-- Projection of the torus to its first circle. -/
def pr1 :
    C(Torus, Circle) :=
  ContinuousMap.fst

/-- Projection of the torus to its second circle. -/
def pr2 :
    C(Torus, Circle) :=
  ContinuousMap.snd

/-- The meridian: one turn in the first factor, constant in the second. -/
def muLoop :
    Path ((1, 1) : Torus) (1, 1) :=
  circPath.prod (Path.refl 1)

/-- The longitude: constant in the first factor, one turn in the second. -/
def lamLoop :
    Path ((1, 1) : Torus) (1, 1) :=
  (Path.refl 1).prod circPath

/-- The `(m, n)` curve, with `m` turns in the meridian direction and `n` in the longitude
direction. -/
def pqCurve (m n : ℤ) :
    Path ((1, 1) : Torus) (1, 1) :=
  (powPath m).prod (powPath n)

/-- The self-map `(z, w) ↦ (w, z)` of the torus. -/
def swapT :
    C(Torus, Torus) :=
  ⟨Prod.swap, continuous_swap⟩

/-- The Dehn twist of the torus, sending `(z, w)` to `(zw, w)`. -/
def dehnT :
    C(Torus, Torus) :=
  _root_.Torus.monomialMap !![1, 1; 0, 1]

/-- A matrix in `SL₂(ℤ)` acts on the torus by this homeomorphism. -/
def torusHomeo
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Torus ≃ₜ Torus :=
  _root_.Torus.monomialHomeo
    (Matrix.SpecialLinearGroup.toGL M)

section Torus

variable (R : Type) [CommRing R]

/-- Push a class of the torus forward to the circle along `g` and take its degree there. -/
def degAlong (g : C(Torus, Circle)) :
    H1 R Torus →ₗ[R] R :=
  (circleEquiv R).toLinearMap.comp
    (H1map R g)

/-- The coefficient of the meridian, as the degree along the first projection. -/
def deg1 :
    H1 R Torus →ₗ[R] R :=
  degAlong R pr1

/-- The coefficient of the longitude, as the degree along the second projection. -/
def deg2 :
    H1 R Torus →ₗ[R] R :=
  degAlong R pr2

lemma deg1_apply (c : H1 R Torus) :
    deg1 R c =
      circleEquiv R (H1map R pr1 c) := rfl

lemma deg2_apply (c : H1 R Torus) :
    deg2 R c =
      circleEquiv R (H1map R pr2 c) := rfl

/-- The first axis `z ↦ (z, 1)` of the torus. -/
def in1 :
    C(Circle, Torus) :=
  (ContinuousMap.id Circle).prodMk
    (ContinuousMap.const Circle 1)

/-- The second axis `w ↦ (1, w)` of the torus. -/
def in2 :
    C(Circle, Torus) :=
  (ContinuousMap.const Circle 1).prodMk
    (ContinuousMap.id Circle)

lemma H1map_in1_circPath :
    H1map R in1 (cls R circPath) =
      cls R muLoop :=
  H1map_cls' R in1 circPath muLoop fun _ => rfl

lemma H1map_in2_circPath :
    H1map R in2 (cls R circPath) =
      cls R lamLoop :=
  H1map_cls' R in2 circPath lamLoop fun _ => rfl

/-- Projecting a class of the torus to both axes and adding the results gives the class back. -/
lemma in1_pr1_add_in2_pr2 (c : H1 R Torus) :
    H1map R in1 (H1map R pr1 c) +
      H1map R in2 (H1map R pr2 c) = c := by
  have e : H1map R in1 ∘ₗ H1map R pr1 + H1map R in2 ∘ₗ H1map R pr2 =
      (LinearMap.id : H1 R Torus →ₗ[R] H1 R Torus) := by
    refine H1_ext R ?_
    rintro ⟨p, q⟩ u
    let v : Path p p := u.map pr1.continuous
    let w : Path q q := u.map pr2.continuous
    -- the loop is homotopic to its first component followed by its second
    have hu : (v.prod (Path.refl q)).trans ((Path.refl p).prod w) |>.Homotopic u := by
      rw [Path.trans_prod_eq_prod_trans, show u = v.prod w by ext t <;> rfl]
      exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl v) (Path.Homotopy.reflTrans w)⟩
    -- sliding the constant coordinate to `1` does not change the classes
    have hv : H1map R in1 (cls R v) = cls R (v.prod (Path.refl q)) := by
      have slide := (ContinuousMap.Homotopic.refl (ContinuousMap.id Circle)).prodMk
        (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined q 1))
      rw [in1, ← H1map_eq_of_homotopic R slide]
      exact H1map_cls' R _ v _ fun _ => rfl
    have hw : H1map R in2 (cls R w) = cls R ((Path.refl p).prod w) := by
      have slide := (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined p 1)).prodMk
        (ContinuousMap.Homotopic.refl (ContinuousMap.id Circle))
      rw [in2, ← H1map_eq_of_homotopic R slide]
      exact H1map_cls' R _ w _ fun _ => rfl
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
      H1map_cls R pr1, H1map_cls R pr2]
    change H1map R in1 (cls R v) + H1map R in2 (cls R w) = cls R u
    rw [← cls_homotopic R hu, cls_trans, hv, hw]
  exact LinearMap.congr_fun e c

/-- The two degrees are the coefficients of a class with respect to meridian and longitude. -/
theorem deg_decomp (c : H1 R Torus) :
    deg1 R c • cls R muLoop +
      deg2 R c • cls R lamLoop = c := by
  rw [deg1_apply, deg2_apply, ← H1map_in1_circPath, ← H1map_in2_circPath, ← map_smul, ← map_smul,
    circleEquiv_smul_circPath, circleEquiv_smul_circPath]
  exact in1_pr1_add_in2_pr2 R c

@[simp]
lemma deg1_mu :
    deg1 R (cls R muLoop) = 1 := by
  have e := H1map_cls' R pr1 muLoop circPath fun _ => rfl
  rw [deg1_apply, e, circleEquiv_circPath]

@[simp]
lemma deg2_lam :
    deg2 R (cls R lamLoop) = 1 := by
  have e := H1map_cls' R pr2 lamLoop circPath fun _ => rfl
  rw [deg2_apply, e, circleEquiv_circPath]

@[simp]
lemma deg1_lam :
    deg1 R (cls R lamLoop) = 0 := by
  have e := H1map_cls' R pr1 lamLoop (Path.refl 1) fun _ => rfl
  rw [deg1_apply, e, cls_refl, map_zero]

@[simp]
lemma deg2_mu :
    deg2 R (cls R muLoop) = 0 := by
  have e := H1map_cls' R pr2 muLoop (Path.refl 1) fun _ => rfl
  rw [deg2_apply, e, cls_refl, map_zero]

/-- The basis of `H₁` of the torus consisting of the meridian and the longitude, in this order. -/
def torusBasis :
    Module.Basis (Fin 2) R (H1 R Torus) :=
  Module.Basis.mk
    (v := ![cls R muLoop, cls R lamLoop])
    (LinearIndependent.pair_iff.2 fun a b hab =>
      ⟨by simpa using congrArg (deg1 R) hab, by simpa using congrArg (deg2 R) hab⟩)
    fun d _ => by
      rw [← deg_decomp R d, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty]
      rw [Set.union_empty, Set.singleton_union]
      exact Submodule.mem_span_pair.2 ⟨deg1 R d, deg2 R d, rfl⟩

@[simp]
theorem torusBasis_zero :
    torusBasis R 0 = cls R muLoop := by
  simp [torusBasis]

@[simp]
theorem torusBasis_one :
    torusBasis R 1 = cls R lamLoop := by
  simp [torusBasis]

theorem swap_mu :
    H1map R swapT (cls R muLoop) =
      cls R lamLoop :=
  H1map_cls' R swapT muLoop lamLoop fun _ => rfl

theorem swap_lam :
    H1map R swapT (cls R lamLoop) =
      cls R muLoop :=
  H1map_cls' R swapT lamLoop muLoop fun _ => rfl

private lemma monomialMap_mu
    (N : Matrix (Fin 2) (Fin 2) ℤ) :
    deg1 R (H1map R (_root_.Torus.monomialMap N)
        (cls R muLoop)) = N 0 0 ∧
      deg2 R (H1map R (_root_.Torus.monomialMap N)
        (cls R muLoop)) = N 1 0 := by
  have top : pr1.comp ((_root_.Torus.monomialMap N).comp in1) = powMap (N 0 0) := by
    ext t; simp [pr1, in1, _root_.Torus.monomialMap_apply, Circle.zpowMap]
  have bot : pr2.comp ((_root_.Torus.monomialMap N).comp in1) = powMap (N 1 0) := by
    ext t; simp [pr2, in1, _root_.Torus.monomialMap_apply, Circle.zpowMap]
  rw [deg1_apply, deg2_apply, ← H1map_in1_circPath]
  simp only [H1map_apply_apply]
  constructor
  · rw [top, H1map_powMap, map_zsmul, circleEquiv_circPath, zsmul_one]
  · rw [bot, H1map_powMap, map_zsmul, circleEquiv_circPath, zsmul_one]

private lemma monomialMap_lam
    (N : Matrix (Fin 2) (Fin 2) ℤ) :
    deg1 R (H1map R (_root_.Torus.monomialMap N)
        (cls R lamLoop)) = N 0 1 ∧
      deg2 R (H1map R (_root_.Torus.monomialMap N)
        (cls R lamLoop)) = N 1 1 := by
  have top : pr1.comp ((_root_.Torus.monomialMap N).comp in2) = powMap (N 0 1) := by
    ext t; simp [pr1, in2, _root_.Torus.monomialMap_apply, Circle.zpowMap]
  have bot : pr2.comp ((_root_.Torus.monomialMap N).comp in2) = powMap (N 1 1) := by
    ext t; simp [pr2, in2, _root_.Torus.monomialMap_apply, Circle.zpowMap]
  rw [deg1_apply, deg2_apply, ← H1map_in2_circPath]
  simp only [H1map_apply_apply]
  constructor
  · rw [top, H1map_powMap, map_zsmul, circleEquiv_circPath, zsmul_one]
  · rw [bot, H1map_powMap, map_zsmul, circleEquiv_circPath, zsmul_one]

theorem dehnT_mu :
    H1map R dehnT (cls R muLoop) =
      cls R muLoop := by
  have col := monomialMap_mu R !![1, 1; 0, 1]
  refine (deg_decomp R _).symm.trans ?_
  simp [dehnT, col.1, col.2]

theorem dehnT_lam :
    H1map R dehnT (cls R lamLoop) =
      cls R muLoop + cls R lamLoop := by
  have col := monomialMap_lam R !![1, 1; 0, 1]
  refine (deg_decomp R _).symm.trans ?_
  simp [dehnT, col.1, col.2]

/-- The determinant of the two coordinates: the alternating form that pairs the meridian with the
longitude to `1`. -/
def torusForm :
    LinearMap.BilinForm R (H1 R Torus) :=
  (deg1 R).smulRight (deg2 R) -
    (deg2 R).smulRight (deg1 R)

lemma torusForm_apply (c d : H1 R Torus) :
    torusForm R c d =
      deg1 R c * deg2 R d - deg2 R c * deg1 R d := by
  simp [torusForm]

theorem torusForm_mu_lam :
    torusForm R (cls R muLoop)
      (cls R lamLoop) = 1 := by
  rw [torusForm_apply, deg1_mu, deg2_lam, deg2_mu, zero_mul, sub_zero, one_mul]

theorem torusForm_isAlt : (torusForm R).IsAlt := by
  intro c
  rw [torusForm_apply]
  ring

theorem torusForm_nondegenerate :
    (torusForm R).Nondegenerate := by
  have sep : ∀ c : H1 R Torus, (∀ d, torusForm R c d = 0) → c = 0 := by
    intro c hc
    -- pairing with the longitude and the meridian reads off the coordinates
    have k₁ : deg1 R c = 0 := by
      have k := hc (cls R lamLoop)
      rwa [torusForm_apply, deg2_lam, deg1_lam, mul_one, mul_zero, sub_zero] at k
    have k₂ : deg2 R c = 0 := by
      have k := hc (cls R muLoop)
      rwa [torusForm_apply, deg2_mu, deg1_mu, mul_zero, mul_one, zero_sub, neg_eq_zero] at k
    calc c = deg1 R c • cls R muLoop + deg2 R c • cls R lamLoop := (deg_decomp R c).symm
      _ = 0 := by rw [k₁, k₂, zero_smul, zero_smul, add_zero]
  refine ⟨sep, fun d hd => sep d fun c => ?_⟩
  rw [← (torusForm_isAlt R).neg_eq, hd, neg_zero]

/-- The form is invariant under the homeomorphisms given by integral matrices of
determinant `1`. -/
theorem torusForm_torusHomeo
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (c d : H1 R Torus) :
    torusForm R (H1equiv R (torusHomeo M) c)
        (H1equiv R (torusHomeo M) d) =
      torusForm R c d := by
  have colμ := monomialMap_mu R M.1
  have colν := monomialMap_lam R M.1
  have row₁ (w : H1 R Torus) : deg1 R (H1map R (_root_.Torus.monomialMap M.1) w) =
      M.1 0 0 * deg1 R w + M.1 0 1 * deg2 R w := by
    conv_lhs => rw [← deg_decomp R w]
    simp [colμ.1, colν.1]; ring
  have row₂ (w : H1 R Torus) : deg2 R (H1map R (_root_.Torus.monomialMap M.1) w) =
      M.1 1 0 * deg1 R w + M.1 1 1 * deg2 R w := by
    conv_lhs => rw [← deg_decomp R w]
    simp [colμ.2, colν.2]; ring
  have unit : (M.1 0 0 : R) * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    have k := congrArg (Int.cast (R := R)) (M.1.det_fin_two.symm.trans M.2)
    push_cast at k
    exact k
  change torusForm R
    (H1map R (_root_.Torus.monomialMap M.1) c) (H1map R (_root_.Torus.monomialMap M.1) d) = _
  rw [torusForm_apply, torusForm_apply, row₁ c, row₂ c, row₁ d, row₂ d]
  linear_combination unit * (deg1 R c * deg2 R d - deg2 R c * deg1 R d)

end Torus

section Transported

variable (R : Type) [CommRing R]
variable {X : Type} [TopologicalSpace X]
variable (f : Torus ≃ₜ X)

/-- The form that a homeomorphism from the torus induces on the first homology of its target. -/
def formOf :
    LinearMap.BilinForm R (H1 R X) :=
  LinearMap.BilinForm.congr
    (H1equiv R f) (torusForm R)

theorem formOf_apply (c d : H1 R Torus) :
    formOf R f (H1equiv R f c)
      (H1equiv R f d) = torusForm R c d := by
  simp [formOf]

theorem formOf_isAlt : (formOf R f).IsAlt := by
  intro u
  obtain ⟨c, rfl⟩ := (H1equiv R f).surjective u
  exact (formOf_apply R f c c).trans (torusForm_isAlt R c)

theorem formOf_nondegenerate :
    (formOf R f).Nondegenerate := by
  have nd := torusForm_nondegenerate R
  exact nd.congr (H1equiv R f)

/-- The basis that a homeomorphism from the torus makes of the meridian and the longitude. -/
def basisOf :
    Module.Basis (Fin 2) R (H1 R X) :=
  (torusBasis R).map (H1equiv R f)

theorem basisOf_zero :
    basisOf R f 0 =
      cls R (muLoop.map f.continuous) := by
  calc basisOf R f 0
      = H1equiv R f (torusBasis R 0) := by rw [basisOf, Module.Basis.map_apply]
    _ = H1equiv R f (cls R muLoop) := by rw [torusBasis_zero]
    _ = cls R (muLoop.map f.continuous) := H1equiv_cls R f muLoop

theorem basisOf_one :
    basisOf R f 1 =
      cls R (lamLoop.map f.continuous) := by
  calc basisOf R f 1
      = H1equiv R f (torusBasis R 1) := by rw [basisOf, Module.Basis.map_apply]
    _ = H1equiv R f (cls R lamLoop) := by rw [torusBasis_one]
    _ = cls R (lamLoop.map f.continuous) := H1equiv_cls R f lamLoop

/-- For coprime `p` and `q`, the class of the `(p, q)` curve spans a maximal isotropic
submodule. -/
theorem maximal_isotropic_of (m n : ℤ)
    (cop : IsCoprime m n) :
    Maximal
      (fun W : Submodule R (H1 R X) =>
        ∀ u ∈ W, ∀ v ∈ W, formOf R f u v = 0)
      (R ∙ cls R
        ((pqCurve m n).map f.continuous)) := by
  have hm : deg1 R (cls R (pqCurve m n)) = m := by
    have k := H1map_cls' R pr1 (pqCurve m n) (powPath m) fun _ => rfl
    rw [deg1_apply, k, circleEquiv_powPath]
  have hn : deg2 R (cls R (pqCurve m n)) = n := by
    have k := H1map_cls' R pr2 (pqCurve m n) (powPath n) fun _ => rfl
    rw [deg2_apply, k, circleEquiv_powPath]
  rw [← H1equiv_cls]
  constructor
  · intro u hu v hv
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hu
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have alt := formOf_isAlt R f
    simp [alt.self_eq_zero]
  · intro W isoW subW w hw
    obtain ⟨c, rfl⟩ := (H1equiv R f).surjective w
    have key := isoW _ (subW (Submodule.mem_span_singleton_self _)) _ hw
    rw [formOf_apply, torusForm_apply, hm, hn] at key
    obtain ⟨a, b, bez⟩ := cop.map (Int.castRingHom R)
    simp only [Int.coe_castRingHom] at bez
    -- the Bézout coefficients give the multiple of the curve that equals `c`
    have k₁ : (a * deg1 R c + b * deg2 R c) * (m : R) = deg1 R c := by
      linear_combination deg1 R c * bez + b * key
    have k₂ : (a * deg1 R c + b * deg2 R c) * (n : R) = deg2 R c := by
      linear_combination deg2 R c * bez - a * key
    have mult : (a * deg1 R c + b * deg2 R c) • cls R (pqCurve m n) = c := by
      rw [← deg_decomp R (cls R (pqCurve m n)), hm, hn, smul_add, smul_smul, smul_smul, k₁, k₂,
        deg_decomp]
    rw [← mult, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end Transported

section SolidTorus

/-- The unit disc of the complex plane, with its boundary. -/
abbrev Disc : Type :=
  Metric.closedBall (0 : ℂ) 1

/-- The solid torus with its boundary, as disc times circle. -/
abbrev ClosedSolidTorus : Type :=
  Disc × Circle

lemma circle_mem_disc (w : Circle) :
    (w : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 w.norm_coe.le

/-- The torus as the boundary of the solid torus. -/
def bdryIncl :
    C(Torus, ClosedSolidTorus) :=
  .prodMk ⟨fun u => ⟨u.1, circle_mem_disc u.1⟩, by fun_prop⟩ ContinuousMap.snd

lemma contractibleSpace_disc :
    ContractibleSpace Disc :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩

variable (R : Type) [CommRing R]

theorem H1_disc :
    Subsingleton (H1 R Disc) :=
  haveI : ContractibleSpace Disc := contractibleSpace_disc
  H1_subsingleton R

/-- The classes of the boundary torus that die in the solid torus are the multiples of the
meridian. -/
theorem ker_bdryIncl :
    (H1map R bdryIncl).ker =
      R ∙ cls R muLoop := by
  have := contractibleSpace_disc
  obtain ⟨o, ho⟩ := id_nullhomotopic Disc
  -- the solid torus retracts to its core, so the projection to the circle loses no homology
  have inj : Function.Injective
      (H1map R (ContinuousMap.snd : C(ClosedSolidTorus, Circle))) :=
    H1map_injective R
      (g := (ContinuousMap.const Circle o).prodMk
        (ContinuousMap.id Circle))
      ((ho.symm.comp (.refl ContinuousMap.fst)).prodMk (.refl ContinuousMap.snd))
  ext c
  have dies : H1map R bdryIncl c = 0 ↔
      deg2 R c = 0 := by
    rw [deg2_apply, ← map_eq_zero_iff _ inj, H1map_apply_apply,
      map_eq_zero_iff _ (circleEquiv R).injective]
    rfl
  rw [LinearMap.mem_ker, dies, Submodule.mem_span_singleton]
  constructor
  · intro h0
    have k := deg_decomp R c
    rw [h0, zero_smul, add_zero] at k
    exact ⟨deg1 R c, k⟩
  · rintro ⟨s, rfl⟩
    rw [map_smul, deg2_mu, smul_zero]

end SolidTorus

end FirstHomology
