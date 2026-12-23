import Canon.Other.Proofs.Manifold.Torsion.CanonicalOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.HomologyClass
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.RealCellularChains
import Canon.Other.Proofs.Lemmas.Topology.CupCochain
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Real classes, cap products with 1-cochains and the canonical homology orientation

The real class of an integral cycle is linear in the cycle and vanishes exactly on rational
boundaries; capping with a 1-cocycle anticommutes with the boundary; the canonical homology
orientation does not depend on the point, the fundamental cycle or the dual bases.
-/

noncomputable section

open CategoryTheory Module
open scoped Manifold ContDiff

namespace Canon

open SingularChainsOver (repr repr_simplexChain)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

variable (X) in
/-- The real homology of a space in one degree. -/
abbrev realHomologyIn (n : ℕ) : Type :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
    (ModuleCat.of ℝ ℝ)).obj (TopCat.of X)

/-- A real homology class in one degree as an element of the total real homology. -/
abbrev totalRealOf (n : ℕ) : realHomologyIn X n →ₗ[ℝ] TotalRealHomology X :=
  DirectSum.lof ℝ ℕ (realHomologyIn X) n

/-- The coordinate in degree `n` of an element of the total real homology. -/
abbrev realComponent (n : ℕ) : TotalRealHomology X →ₗ[ℝ] realHomologyIn X n :=
  DirectSum.component ℝ ℕ (realHomologyIn X) n

/-- The part in degree `n` of an element of the total real homology, as a total class. -/
def realDegreePart (n : ℕ) : TotalRealHomology X →ₗ[ℝ] TotalRealHomology X :=
  totalRealOf n ∘ₗ realComponent n

lemma exists_isRealClassOf {c : singularChains X n} (hc : IsSingularCycle c) :
    ∃ v, IsRealClassOf ⟨n, c⟩ v := by
  obtain ⟨z, hz⟩ := ChainHomology.exists_iCycles_eq (singularChainsOver ℝ X) n
    (c := coeffChain ℝ n c) (by
      refine (d_coeffChain_pred ℝ c).trans ?_
      exact (congrArg _ hc).trans (map_zero _))
  exact ⟨_, z, hz, rfl⟩

lemma IsRealClassOf.unique {c : Σ n, singularChains X n} {v w : TotalRealHomology X}
    (hv : IsRealClassOf c v) (hw : IsRealClassOf c w) : v = w := by
  obtain ⟨z, hz, rfl⟩ := hv
  obtain ⟨z', hz', rfl⟩ := hw
  rw [ChainHomology.iCycles_injective _ _ (hz.trans hz'.symm)]

lemma IsRealClassOf.realDegreePart_eq {c : Σ n, singularChains X n} {v : TotalRealHomology X}
    (hv : IsRealClassOf c v) : realDegreePart c.1 v = v := by
  obtain ⟨z, -, rfl⟩ := hv
  exact congrArg (totalRealOf c.1)
    (DirectSum.component.lof_self ℝ (M := realHomologyIn X) c.1 _)

lemma IsRealClassOf.realDegreePart_ne {c : Σ n, singularChains X n} {v : TotalRealHomology X}
    (hv : IsRealClassOf c v) {m : ℕ} (hm : m ≠ c.1) : realDegreePart m v = 0 := by
  obtain ⟨z, -, rfl⟩ := hv
  refine (congrArg (totalRealOf m) ?_).trans (map_zero _)
  exact DirectSum.of_eq_of_ne _ _ _ hm

lemma IsRealClassOf.add {c d : singularChains X n} {v w : TotalRealHomology X}
    (hv : IsRealClassOf ⟨n, c⟩ v) (hw : IsRealClassOf ⟨n, d⟩ w) :
    IsRealClassOf ⟨n, c + d⟩ (v + w) := by
  obtain ⟨z, hz, rfl⟩ := hv
  obtain ⟨z', hz', rfl⟩ := hw
  refine ⟨z + z', ?_, ?_⟩
  · rw [map_add, hz, hz']
    exact (map_add (coeffChain ℝ n) c d).symm
  · rw [map_add]
    exact (map_add (totalRealOf n) _ _).symm

lemma IsRealClassOf.zsmul {c : singularChains X n} {v : TotalRealHomology X} (m : ℤ)
    (hv : IsRealClassOf ⟨n, c⟩ v) : IsRealClassOf ⟨n, m • c⟩ ((m : ℝ) • v) := by
  obtain ⟨z, hz, rfl⟩ := hv
  refine ⟨(m : ℝ) • z, ?_, ?_⟩
  · rw [map_smul, hz, Int.cast_smul_eq_zsmul]
    exact (map_zsmul (coeffChain ℝ n) m c).symm
  · rw [map_smul]
    exact ((totalRealOf n).map_smul _ _).symm

lemma isRealClassOf_zero : IsRealClassOf (X := X) ⟨n, 0⟩ 0 :=
  ⟨0, (map_zero _).trans (map_zero (coeffChain ℝ n)).symm, by
    rw [map_zero]
    exact (map_zero (totalRealOf n)).symm⟩

lemma IsRealClassOf.neg {c : singularChains X n} {v : TotalRealHomology X}
    (hv : IsRealClassOf ⟨n, c⟩ v) : IsRealClassOf ⟨n, -c⟩ (-v) := by
  simpa using hv.zsmul (-1)

lemma isRealClassOf_sum {ι : Type*} (s : Finset ι) {c : ι → singularChains X n}
    {v : ι → TotalRealHomology X} (m : ι → ℤ) (h : ∀ i ∈ s, IsRealClassOf ⟨n, c i⟩ (v i)) :
    IsRealClassOf ⟨n, ∑ i ∈ s, m i • c i⟩ (∑ i ∈ s, (m i : ℝ) • v i) := by
  classical
  induction s using Finset.induction with
  | empty => exact isRealClassOf_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ((h i (Finset.mem_insert_self i s)).zsmul (m i)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A boundary has class zero. -/
lemma isRealClassOf_boundary (w : singularChains X (n + 1)) :
    IsRealClassOf ⟨n, singularBoundary X n w⟩ 0 := by
  refine ⟨((singularChainsOver ℝ X).toCycles (n + 1) n).hom (coeffChain ℝ (n + 1) w), ?_, ?_⟩
  · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((singularChainsOver ℝ X).toCycles_i (n + 1) n)) _).trans (d_coeffChain ℝ w)
  · refine ((congrArg (totalRealOf n) ?_).trans (map_zero _)).symm
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((singularChainsOver ℝ X).toCycles_comp_homologyπ (n + 1) n)) _

lemma IsRealClassOf.congr_boundary {c c' : singularChains X n} {v : TotalRealHomology X}
    (hv : IsRealClassOf ⟨n, c⟩ v) {w : singularChains X (n + 1)}
    (h : c' = c + singularBoundary X n w) : IsRealClassOf ⟨n, c'⟩ v := by
  subst h
  simpa using hv.add (isRealClassOf_boundary w)

/-- The real extension of an integral cochain. -/
def realEval (g : SingularSimplex X n → ℤ) : (singularChainsOver ℝ X).X n →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun σ => (g σ : ℝ)) ∘ₗ (repr ℝ X n).toLinearMap

lemma realEval_simplexChain (g : SingularSimplex X n → ℤ) (σ : SingularSimplex X n) :
    realEval g (simplexChain ℝ σ) = g σ := by
  simp [realEval, repr_simplexChain]

lemma realEval_coeffChain (g : SingularSimplex X n → ℤ) (c : singularChains X n) :
    realEval g (coeffChain ℝ n c) = (evalChain g c : ℤ) :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (realEval g).toAddMonoidHom.comp (coeffChain ℝ n))
    (g := (Int.castAddHom ℝ).comp (evalChain g)) fun σ => by
      simp [coeffChain, realEval_simplexChain]) c

lemma realEval_d {g : SingularSimplex X n → ℤ}
    (hg : ∀ w, evalChain g (singularBoundary X n w) = 0) (w : (singularChainsOver ℝ X).X (n + 1)) :
    realEval g (((singularChainsOver ℝ X).d (n + 1) n).hom w) = 0 := by
  have h : realEval g ∘ₗ ((singularChainsOver ℝ X).d (n + 1) n).hom = 0 := by
    refine SingularChainsOver.linearMap_ext fun σ => ?_
    have e : simplexChain ℝ σ = coeffChain ℝ (n + 1) (SingularSimplex.toChain σ) := by
      simp [coeffChain]
    simp only [LinearMap.comp_apply, e, LinearMap.zero_apply]
    rw [show ((singularChainsOver ℝ X).d (n + 1) n).hom (coeffChain ℝ (n + 1)
        (SingularSimplex.toChain σ)) = coeffChain ℝ n
          (singularBoundary X n (SingularSimplex.toChain σ)) from
      d_coeffChain ℝ _, realEval_coeffChain, hg, Int.cast_zero]
  exact LinearMap.congr_fun h w

/-- A cocycle takes on a class the value prescribed by any expression through other classes. -/
lemma evalChain_eq_of_isRealClassOf {ι : Type*} [Fintype ι] {g : SingularSimplex X n → ℤ}
    (hg : ∀ w, evalChain g (singularBoundary X n w) = 0) {z : singularChains X n}
    {h : ι → singularChains X n} {v : TotalRealHomology X} {u : ι → TotalRealHomology X}
    (hz : IsRealClassOf ⟨n, z⟩ v) (hh : ∀ l, IsRealClassOf ⟨n, h l⟩ (u l)) (a : ι → ℝ)
    (hva : v = ∑ l, a l • u l) :
    (evalChain g z : ℝ) = ∑ l, a l * (evalChain g (h l) : ℤ) := by
  obtain ⟨y, hy, rfl⟩ := hz
  choose y' hy' hu using hh
  have h0 : ((singularChainsOver ℝ X).homologyπ n).hom (y - ∑ l, a l • y' l) = 0 := by
    have hv := congrArg (realComponent n) hva
    rw [map_sum] at hv
    simp only [map_smul, hu] at hv
    simp only [map_sub, map_sum, map_smul]
    refine sub_eq_zero.2 ((DirectSum.component.lof_self ℝ (M := realHomologyIn X) n _).symm.trans
      (hv.trans (Finset.sum_congr rfl fun l _ => congrArg (a l • ·) ?_)))
    exact DirectSum.component.lof_self ℝ (M := realHomologyIn X) n _
  obtain ⟨w, hw⟩ := (ChainHomology.homologyπ_eq_zero_iff _ _ _).1 h0
  have e := congrArg (realEval g) hw
  rw [realEval_d hg] at e
  simp only [map_sub, map_sum, map_smul, hy, hy', realEval_coeffChain, smul_eq_mul] at e
  linarith

/-! ### The cap product -/

lemma capOne_toChain (f : SingularSimplex X 1 → ℤ) (σ : SingularSimplex X (n + 1)) :
    capOne f n σ.toChain = f (SingularSimplex.edge σ 0 1) • (σ.face 0).toChain := by
  rw [capOne, evalChain_toChain]
  refine congrArg (fun τ => f τ • (σ.face 0).toChain) (congrArg σ.comp ?_)
  refine ContinuousMap.ext fun t => congrArg (fun g => stdSimplex.map g t) (funext fun k => ?_)
  fin_cases k <;> rfl

lemma face_face_zero (σ : SingularSimplex X (n + 2)) (i : Fin (n + 2)) :
    (σ.face i.succ).face 0 = (σ.face 0).face i := by
  refine ContinuousMap.ext fun t => congrArg σ ?_
  refine (stdSimplex.map_comp_apply _ _ _).trans
    (Eq.trans ?_ (stdSimplex.map_comp_apply _ _ _).symm)
  refine congrArg (fun g => stdSimplex.map g t) (funext fun l => ?_)
  simp

/-- The cocycle condition on the first triangle of a simplex. -/
lemma cocycle_edges {f : SingularSimplex X 1 → ℤ}
    (hf : ∀ w, evalChain f (singularBoundary X 1 w) = 0) (σ : SingularSimplex X n)
      (i j k : Fin (n + 1)) :
    f (SingularSimplex.edge σ j k) - f (SingularSimplex.edge σ i k) + f (SingularSimplex.edge σ i j) = 0 := by
  let τ : SingularSimplex X 2 := σ.comp ⟨stdSimplex.map ![i, j, k], stdSimplex.continuous_map _⟩
  have hτ : ∀ l : Fin 3, τ.face l =
      SingularSimplex.edge σ (![i, j, k] (l.succAbove 0)) (![i, j, k] (l.succAbove 1)) :=
        fun l => by
    refine ContinuousMap.ext fun t => congrArg σ ?_
    refine (stdSimplex.map_comp_apply _ _ _).trans ?_
    refine congrArg (fun g => stdSimplex.map g t) (funext fun m => ?_)
    fin_cases m <;> rfl
  have h := hf τ.toChain
  rw [singularBoundary_toChain, Fin.sum_univ_three] at h
  simp only [map_add, map_zsmul, evalChain_toChain, hτ] at h
  simpa [sub_eq_add_neg, add_assoc, Fin.succAbove_ne_zero_zero, Fin.succAbove] using h

/-- Capping with a cocycle anticommutes with the boundary. -/
lemma singularBoundary_capOne {f : SingularSimplex X 1 → ℤ}
    (hf : ∀ w, evalChain f (singularBoundary X 1 w) = 0) (z : singularChains X (n + 2)) :
    singularBoundary X n (capOne f (n + 1) z) = -capOne f n (singularBoundary X (n + 1) z) := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (singularBoundary X n).comp (capOne f (n + 1)))
    (g := -((capOne f n).comp (singularBoundary X (n + 1)))) fun σ => ?_) z
  have hrest : ∀ i : Fin (n + 1),
    SingularSimplex.edge (σ.face i.succ.succ) 0 1 = SingularSimplex.edge σ 0 1 :=
    fun i => by
      rw [SingularSimplex.edge_face]
      rw [show i.succ.succ.succAbove (0 : Fin (n + 2)) = 0 from Fin.succAbove_ne_zero_zero
        (Fin.succ_ne_zero _), show i.succ.succ.succAbove (1 : Fin (n + 2)) = 1 from ?_]
      rw [← Fin.succ_zero_eq_one, Fin.succ_succAbove_succ, Fin.succAbove_ne_zero_zero
        (Fin.succ_ne_zero _), Fin.succ_zero_eq_one]
  have h0 : SingularSimplex.edge (σ.face 0) 0 1 = SingularSimplex.edge σ 1 2 := by
    rw [SingularSimplex.edge_face, Fin.succAbove_zero]; rfl
  have h1 : SingularSimplex.edge (σ.face (Fin.succ 0)) 0 1 = SingularSimplex.edge σ 0 2 := by
    rw [SingularSimplex.edge_face]; rfl
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, singularBoundary_toChain, map_sum,
    map_zsmul, capOne_toChain]
  rw [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n + 2),
    Fin.sum_univ_succ (n := n + 1)]
  simp only [h0, h1, hrest, face_face_zero, Fin.val_zero, Fin.val_succ]
  have key : ∀ {A : Type} [AddCommGroup A] (u v w : ℤ) (x : A) (F : Fin (n + 1) → A),
      u - v + w = 0 →
      w • ((-1 : ℤ) ^ 0 • x + ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) • F i) =
        -((-1 : ℤ) ^ 0 • u • x + ((-1 : ℤ) ^ (0 + 1) • v • x +
          ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1 + 1) • w • F i)) := by
    intro A _ u v w x F h
    obtain rfl : w = v - u := by omega
    have e : ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1 + 1) • (v - u) • F i =
        -((v - u) • ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) • F i) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ _ ((i : ℕ) + 1)]; module
    rw [e]
    module
  exact key _ _ _ _ _ (cocycle_edges hf σ 0 1 2)

/-- Cochains of degree zero cap chains by the value at the first vertex. -/
def capZero (φ : X → ℤ) (n : ℕ) : singularChains X n →+ singularChains X n :=
  evalChain fun σ => φ (σ (stdSimplex.vertex 0)) • σ.toChain

/-- Capping a cycle with a coboundary gives a boundary. -/
lemma capOne_coboundary {g : SingularSimplex X 1 → ℤ} (φ : X → ℤ)
    (hg : ∀ τ, g τ = φ (τ (stdSimplex.vertex 1)) - φ (τ (stdSimplex.vertex 0)))
    {z : singularChains X (n + 1)} (hz : singularBoundary X n z = 0) :
    capOne g n z = singularBoundary X n (-capZero φ (n + 1) z) := by
  have h : capOne g n z + singularBoundary X n (capZero φ (n + 1) z) =
      capZero φ n (singularBoundary X n z) := by
    refine DFunLike.congr_fun (singularChains_addHom_ext
      (f := capOne g n + (singularBoundary X n).comp (capZero φ (n + 1)))
      (g := (capZero φ n).comp (singularBoundary X n)) fun σ => ?_) z
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, capOne_toChain, capZero,
      evalChain_toChain, map_zsmul, singularBoundary_toChain, map_sum, hg]
    rw [Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n + 1)]
    have hv : ∀ k : Fin (n + 2), (σ.face k) (stdSimplex.vertex 0) =
        σ (stdSimplex.vertex (k.succAbove 0)) := fun k => congrArg σ (stdSimplex.map_vertex _ _)
    have he : ∀ i, SingularSimplex.edge σ 0 1 (stdSimplex.vertex i) =
        σ (stdSimplex.vertex (![0, 1] i)) := fun i => congrArg σ (stdSimplex.map_vertex _ _)
    simp only [hv, he, Fin.val_zero, Fin.val_succ, Fin.succAbove_zero,
      Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _), Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.succ_zero_eq_one]
    have key : ∀ {A : Type} [AddCommGroup A] (u v : ℤ) (x : A) (F : Fin (n + 1) → A),
        (v - u) • x + u • ((-1 : ℤ) ^ 0 • x + ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) • F i) =
          (-1 : ℤ) ^ 0 • v • x + ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) • u • F i := by
      intro A _ u v x F
      simp only [smul_add, Finset.smul_sum, pow_zero, one_smul, smul_comm u, sub_smul]
      abel
    exact key _ _ _ _
  rw [hz, map_zero] at h
  rw [map_neg, eq_neg_iff_add_eq_zero, h]

lemma edge_zero_one (σ : SingularSimplex X 1) : σ.edge 0 1 = σ := by
  refine ContinuousMap.ext fun t => congrArg σ ?_
  show stdSimplex.map (![0, 1] : Fin 2 → Fin 2) t = t
  rw [show (![0, 1] : Fin 2 → Fin 2) = id by ext i; fin_cases i <;> rfl]
  exact stdSimplex.map_id_apply t

/-- An integral cochain vanishing on all cycles is a coboundary. -/
lemma exists_eq_coboundary {g : SingularSimplex X 1 → ℤ}
    (hg : ∀ z, singularBoundary X 0 z = 0 → evalChain g z = 0) :
    ∃ φ : X → ℤ, ∀ τ, g τ = φ (τ (stdSimplex.vertex 1)) - φ (τ (stdSimplex.vertex 0)) := by
  classical
  let base : X → X := fun x => (Quotient.mk (pathSetoid X) x).out
  have hbase : ∀ x, Joined (base x) x := fun x => Quotient.mk_out (s := pathSetoid X) x
  let γ := fun x => (hbase x).somePath
  refine ⟨fun x => evalChain g (Hurewicz.chain (Hurewicz.pathSimplex (γ x))), fun τ => ?_⟩
  have hjoin : base (τ (stdSimplex.vertex 0)) = base (τ (stdSimplex.vertex 1)) :=
    congrArg Quotient.out (Quotient.sound (s := pathSetoid X)
      (JoinedIn.joined_subtype
        (((convex_stdSimplex ℝ (Fin 2)).isPathConnected ⟨_, (stdSimplex.vertex 0).2⟩).joinedIn _
          (stdSimplex.vertex 0).2 _ (stdSimplex.vertex 1).2) |>.map τ.continuous))
  set a := τ (stdSimplex.vertex 0) with ha
  set b := τ (stdSimplex.vertex 1) with hb
  have hτ : singularBoundary X 0 τ.toChain = Hurewicz.pointChain b - Hurewicz.pointChain a := by
    rw [singularBoundary_toChain, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_zsmul,
      ← sub_eq_add_neg]
    congr 1 <;>
      exact congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => congrArg τ
        (by rw [Subsingleton.elim t (stdSimplex.vertex 0)]; exact stdSimplex.map_vertex _ _))
  have h := hg (τ.toChain - Hurewicz.chain (Hurewicz.pathSimplex (γ b))
    + Hurewicz.chain (Hurewicz.pathSimplex (γ a))) (by
      rw [map_add, map_sub, hτ]
      erw [EulerChain.singularBoundary_pathSimplex, EulerChain.singularBoundary_pathSimplex]
      rw [hjoin]
      abel)
  rw [map_add, map_sub, evalChain_toChain] at h
  show g τ = evalChain g _ - evalChain g _
  omega

end Canon

end
