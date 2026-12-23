import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SingularChains
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Singular homology of the circle, with coefficients

The covering of the circle by the line lets chains of the circle be lifted; the translation by
one acts freely on the simplices of the line. It follows that the cycles of the circle are
homologous to multiples of a point in degree `0`, of one loop in degree `1`, and to zero above.
-/

noncomputable section

open CategoryTheory AlgebraicTopology

namespace Canon.CircleHomology

open SingularChainsOver

variable {R : Type} [CommRing R] {n : ℕ}

/-- The projection of the line onto the circle. -/
def proj : C(ℝ, AddCircle (1 : ℝ)) := ⟨((↑) : ℝ → AddCircle (1 : ℝ)), continuous_quotient_mk'⟩

/-- The translation of the line by one. -/
def shift : C(ℝ, ℝ) := ⟨(· + 1), continuous_id.add continuous_const⟩

theorem proj_shift : proj.comp shift = proj :=
  ContinuousMap.ext fun x => AddCircle.coe_add_period (1 : ℝ) x

theorem isCoveringMap_proj : IsCoveringMap proj := AddCircle.isCoveringMap_coe _

/-- The difference of translation and identity on chains of the line. -/
def shiftSubOne (R : Type) [CommRing R] (n : ℕ) :
    (singularChainsOver R ℝ).X n →ₗ[R] (singularChainsOver R ℝ).X n :=
  ((map R shift).f n).hom - LinearMap.id

theorem map_proj_shiftSubOne (u : (singularChainsOver R ℝ).X n) :
    ((map R proj).f n).hom (shiftSubOne R n u) = 0 := by
  have : ((map R proj).f n).hom ∘ₗ shiftSubOne R n = 0 := linearMap_ext fun σ => by
    simp only [LinearMap.comp_apply, shiftSubOne, LinearMap.sub_apply, map_sub,
      LinearMap.id_apply, LinearMap.zero_apply]
    erw [map_simplexChain, map_simplexChain, map_simplexChain]
    rw [← ContinuousMap.comp_assoc, proj_shift, sub_self]
  exact LinearMap.congr_fun this u

/-- The first vertex of the simplex. -/
def vertexZero (n : ℕ) : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨_, single_mem_stdSimplex ℝ (0 : Fin (n + 1))⟩

theorem exists_lift (τ : C(stdSimplex ℝ (Fin (n + 1)), AddCircle (1 : ℝ))) :
    ∃ σ : C(stdSimplex ℝ (Fin (n + 1)), ℝ), proj.comp σ = τ := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, (vertexZero n).2⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (τ (vertexZero n))
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    isCoveringMap_proj.existsUnique_continuousMap_lifts τ (vertexZero n) e he
  exact ⟨F, ContinuousMap.ext fun t => congrFun hF t⟩

theorem map_proj_surjective (c : (singularChainsOver R (AddCircle (1 : ℝ))).X n) :
    ∃ u, ((map R proj).f n).hom u = c := by
  have h : LinearMap.range ((map R proj).f n).hom = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun c => ?_
    rw [← (SingularChainsOver.repr R _ n).symm_apply_apply c]
    induction SingularChainsOver.repr R _ n c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add]
      exact add_mem hf hg
    | single τ r =>
      obtain ⟨σ, rfl⟩ := exists_lift τ
      rw [repr_symm_single, ← map_simplexChain proj σ]
      exact Submodule.smul_mem _ _ ⟨_, rfl⟩
  exact LinearMap.range_eq_top.mp h c

theorem repr_map_shift (u : (singularChainsOver R ℝ).X n) :
    SingularChainsOver.repr R ℝ n (((map R shift).f n).hom u)
      = Finsupp.mapDomain (shift.comp ·) (SingularChainsOver.repr R ℝ n u) := by
  have : (SingularChainsOver.repr R ℝ n).toLinearMap ∘ₗ ((map R shift).f n).hom
      = Finsupp.lmapDomain R R (shift.comp ·) ∘ₗ (SingularChainsOver.repr R ℝ n).toLinearMap :=
    linearMap_ext fun σ => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      erw [map_simplexChain, repr_simplexChain, repr_simplexChain]
      simp
  exact LinearMap.congr_fun this u

theorem shiftSubOne_injective {u : (singularChainsOver R ℝ).X n}
    (h : shiftSubOne R n u = 0) : u = 0 := by
  set f := SingularChainsOver.repr R ℝ n u with hf
  have hinv : Finsupp.mapDomain (shift.comp ·) f = f := by
    rw [hf, ← repr_map_shift]
    exact congrArg _ (sub_eq_zero.mp h)
  suffices f = 0 from (SingularChainsOver.repr R ℝ n).map_eq_zero_iff.mp this
  by_contra hne
  obtain ⟨σ, hσ, hmax⟩ := f.support.exists_max_image (fun σ => σ (vertexZero n))
    (Finsupp.support_nonempty_iff.mpr hne)
  have hinj : Function.Injective (fun σ : C(stdSimplex ℝ (Fin (n + 1)), ℝ) => shift.comp σ) :=
    fun a b hab => ContinuousMap.ext fun t => add_right_cancel (DFunLike.congr_fun hab t)
  have hmem : shift.comp σ ∈ f.support := by
    rw [Finsupp.mem_support_iff, ← hinv]
    rw [Finsupp.mapDomain_apply hinj]
    exact Finsupp.mem_support_iff.mp hσ
  have := hmax _ hmem
  change σ (vertexZero n) + 1 ≤ σ (vertexZero n) at this
  linarith

theorem sub_mem_range_shiftSubOne (σ : C(stdSimplex ℝ (Fin (n + 1)), ℝ)) (m : ℤ) :
    simplexChain R (⟨fun t => σ t + m, σ.continuous.add continuous_const⟩ :
        C(stdSimplex ℝ (Fin (n + 1)), ℝ)) - simplexChain R σ
      ∈ LinearMap.range (shiftSubOne R n) := by
  let τ : ℤ → C(stdSimplex ℝ (Fin (n + 1)), ℝ) := fun m =>
    ⟨fun t => σ t + m, σ.continuous.add continuous_const⟩
  have hstep : ∀ m, simplexChain R (τ (m + 1)) - simplexChain R (τ m)
      ∈ LinearMap.range (shiftSubOne R n) := fun m => ⟨simplexChain R (τ m), by
    simp only [shiftSubOne, LinearMap.sub_apply, LinearMap.id_apply]
    erw [map_simplexChain]
    congr 2
    ext t
    simp [τ, shift, add_assoc]⟩
  change simplexChain R (τ m) - simplexChain R σ ∈ _
  induction m using Int.induction_on with
  | zero =>
    rw [show τ 0 = σ from ContinuousMap.ext fun t => by simp [τ], sub_self]
    exact Submodule.zero_mem _
  | succ i ih => simpa using add_mem (hstep i) ih
  | pred i ih =>
    have h := hstep (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h
    simpa using sub_mem ih h

theorem map_proj_eq_zero {u : (singularChainsOver R ℝ).X n}
    (h : ((map R proj).f n).hom u = 0) : ∃ v, shiftSubOne R n v = u := by
  choose s hs using exists_lift (n := n)
  let L : (singularChainsOver R (AddCircle (1 : ℝ))).X n →ₗ[R] (singularChainsOver R ℝ).X n :=
    Finsupp.linearCombination R (fun τ => simplexChain R (s τ))
      ∘ₗ (SingularChainsOver.repr R _ n).toLinearMap
  have key : (LinearMap.range (shiftSubOne R n)).mkQ
      = ((LinearMap.range (shiftSubOne R n)).mkQ ∘ₗ L) ∘ₗ ((map R proj).f n).hom :=
    linearMap_ext fun σ => by
      simp only [LinearMap.comp_apply, L, LinearEquiv.coe_coe]
      erw [map_simplexChain, repr_simplexChain, Finsupp.linearCombination_single, one_smul]
      refine ((Submodule.Quotient.eq _).mpr ?_).symm
      have hq : ∀ t, ∃ m : ℤ, s (proj.comp σ) t = σ t + m := fun t => by
        obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
          (show ((s (proj.comp σ) t - σ t : ℝ) : AddCircle (1 : ℝ)) = 0 by
            rw [AddCircle.coe_sub, sub_eq_zero]
            exact DFunLike.congr_fun (hs (proj.comp σ)) t)
        exact ⟨m, by rw [zsmul_one] at hm; linarith⟩
      obtain ⟨m, hm⟩ := hq (vertexZero n)
      have hall : ∀ t, s (proj.comp σ) t = σ t + m := by
        have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
          (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, (vertexZero n).2⟩
        exact fun t => congrFun (isCoveringMap_proj.eq_of_comp_eq
          (s (proj.comp σ)).continuous (σ.continuous.add continuous_const)
          (funext fun t => by
            simp only [Function.comp_apply]
            exact (DFunLike.congr_fun (hs (proj.comp σ)) t).trans (by
              change ((σ t : ℝ) : AddCircle (1 : ℝ)) = ((σ t + m : ℝ) : AddCircle (1 : ℝ))
              rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, zsmul_one m⟩,
                add_zero])) (vertexZero n) hm) t
      rw [show s (proj.comp σ)
        = ⟨fun t => σ t + m, σ.continuous.add continuous_const⟩ from ContinuousMap.ext hall]
      exact sub_mem_range_shiftSubOne σ m
  have h0 := LinearMap.congr_fun key u
  rw [LinearMap.comp_apply, h, map_zero] at h0
  exact (Submodule.Quotient.mk_eq_zero _).mp h0

/-- Every cycle of the line in positive degree is a boundary. -/
theorem exists_d_eq_of_d_eq_zero {u : (singularChainsOver R ℝ).X (n + 1)}
    (h : ((singularChainsOver R ℝ).d (n + 1) n).hom u = 0) :
    ∃ w, ((singularChainsOver R ℝ).d (n + 2) (n + 1)).hom w = u := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit ℝ
  have hz : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj
      (ModuleCat.of R R)).obj (TopCat.of ℝ)) := by
    have hp : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj
        (ModuleCat.of R R)).obj (TopCat.of Unit)) :=
      isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} R) (n + 1)
        (ModuleCat.of R R) (TopCat.of Unit) (Nat.succ_ne_zero n)
    obtain ⟨H⟩ := e.left_inv
    have hid := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom (e.invFun.comp e.toFun)) (g := TopCat.ofHom (ContinuousMap.id ℝ)) H
      (ModuleCat.of R R) (n + 1)
    let F := (singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj (ModuleCat.of R R)
    have hcomp : F.map (TopCat.ofHom e.toFun) ≫ F.map (TopCat.ofHom e.invFun) = 𝟙 _ := by
      rw [← F.map_comp, ← TopCat.ofHom_comp]
      exact hid.trans (F.map_id _)
    rw [Limits.IsZero.iff_id_eq_zero, ← hcomp, hp.eq_zero_of_tgt (F.map (TopCat.ofHom e.toFun)),
      Limits.zero_comp]
  have hex : (singularChainsOver R ℝ).ExactAt (n + 1) :=
    ((singularChainsOver R ℝ).exactAt_iff_isZero_homology (n + 1)).mpr hz
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  exact hex u h

theorem shiftSubOne_d (u : (singularChainsOver R ℝ).X (n + 1)) :
    ((singularChainsOver R ℝ).d (n + 1) n).hom (shiftSubOne R (n + 1) u)
      = shiftSubOne R n (((singularChainsOver R ℝ).d (n + 1) n).hom u) := by
  simp only [shiftSubOne, LinearMap.sub_apply, map_sub, LinearMap.id_apply]
  congr 1
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((map R shift).comm (n + 1) n)) u

theorem map_proj_d (u : (singularChainsOver R ℝ).X (n + 1)) :
    ((map R proj).f n).hom (((singularChainsOver R ℝ).d (n + 1) n).hom u)
      = ((singularChainsOver R (AddCircle (1 : ℝ))).d (n + 1) n).hom
        (((map R proj).f (n + 1)).hom u) :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((map R proj).comm (n + 1) n)) u).symm

/-- The sum of the coefficients of a chain. -/
def augmentation (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] :
    (singularChainsOver R X).X 0 →ₗ[R] R :=
  Finsupp.linearCombination R (fun _ => (1 : R))
    ∘ₗ (SingularChainsOver.repr R X 0).toLinearMap

theorem augmentation_simplexChain {X : Type} [TopologicalSpace X]
    (σ : C(stdSimplex ℝ (Fin 1), X)) : augmentation R X (simplexChain R σ) = 1 := by
  simp only [augmentation, LinearMap.comp_apply, LinearEquiv.coe_coe]
  erw [repr_simplexChain]
  simp

theorem augmentation_d {X : Type} [TopologicalSpace X] (w : (singularChainsOver R X).X 1) :
    augmentation R X (((singularChainsOver R X).d 1 0).hom w) = 0 := by
  have : augmentation R X ∘ₗ ((singularChainsOver R X).d 1 0).hom = 0 := linearMap_ext fun σ => by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [show (singularChainsOver R X).d 1 0 = (singularChainsOver R X).d (0 + 1) 0 from rfl,
      d_simplexChain, map_sum, Fin.sum_univ_two]
    simp [augmentation_simplexChain]
  exact LinearMap.congr_fun this w

/-- The constant simplex at a point. -/
def pointSimplex {X : Type} [TopologicalSpace X] (x : X) : C(stdSimplex ℝ (Fin 1), X) :=
  ContinuousMap.const _ x

/-- The straight segment of the line from `a` to `b`. -/
def segment (a b : ℝ) : C(stdSimplex ℝ (Fin 2), ℝ) where
  toFun t := t.1 0 * a + t.1 1 * b
  continuous_toFun := (((continuous_apply 0).comp continuous_subtype_val).mul
    continuous_const).add (((continuous_apply 1).comp continuous_subtype_val).mul continuous_const)

theorem d_segment (a b : ℝ) :
    ((singularChainsOver R ℝ).d 1 0).hom (simplexChain R (segment a b))
      = simplexChain R (pointSimplex b) - simplexChain R (pointSimplex a) := by
  rw [show (singularChainsOver R ℝ).d 1 0 = (singularChainsOver R ℝ).d (0 + 1) 0 from rfl,
    d_simplexChain, Fin.sum_univ_two]
  have hv : ∀ t : stdSimplex ℝ (Fin 1), t = stdSimplex.vertex 0 := fun t =>
    Subtype.ext (funext fun i => by
      have ht : t.1 0 = 1 := by simpa using t.2.2
      fin_cases i
      simpa using ht)
  have h0 : (segment a b).comp (face 0) = pointSimplex b := by
    ext t
    rw [hv t]
    change segment a b (stdSimplex.map (Fin.succAbove 0) (stdSimplex.vertex 0)) = b
    rw [stdSimplex.map_vertex]
    simp [segment]
  have h1 : (segment a b).comp (face 1) = pointSimplex a := by
    ext t
    rw [hv t]
    change segment a b (stdSimplex.map (Fin.succAbove 1) (stdSimplex.vertex 0)) = a
    rw [stdSimplex.map_vertex]
    simp [segment]
  rw [h0, h1]
  simp [sub_eq_add_neg]

theorem exists_d_eq_sub_augmentation (u : (singularChainsOver R ℝ).X 0) :
    ∃ v, ((singularChainsOver R ℝ).d 1 0).hom v
      = u - augmentation R ℝ u • simplexChain R (pointSimplex (0 : ℝ)) := by
  let L : (singularChainsOver R ℝ).X 0 →ₗ[R] (singularChainsOver R ℝ).X 1 :=
    Finsupp.linearCombination R (fun σ => simplexChain R (segment 0 (σ (vertexZero 0))))
      ∘ₗ (SingularChainsOver.repr R ℝ 0).toLinearMap
  refine ⟨L u, ?_⟩
  have : ((singularChainsOver R ℝ).d 1 0).hom ∘ₗ L
      = LinearMap.id - (augmentation R ℝ).smulRight (simplexChain R (pointSimplex (0 : ℝ))) :=
    linearMap_ext fun σ => by
      simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.smulRight_apply]
      erw [repr_simplexChain, Finsupp.linearCombination_single, one_smul, d_segment,
        augmentation_simplexChain, one_smul]
      congr 2
      ext t
      exact congrArg σ (Subtype.ext (funext fun i => by
        have ht : t.1 0 = 1 := by simpa using t.2.2
        fin_cases i
        simp [vertexZero, ht]))
  exact LinearMap.congr_fun this u

/-- The loop once round the circle, as a singular simplex. -/
def loop : C(stdSimplex ℝ (Fin 2), AddCircle (1 : ℝ)) :=
  proj.comp (segment 0 1)

theorem d_segment_eq :
    ((singularChainsOver R ℝ).d 1 0).hom (simplexChain R (segment 0 1))
      = shiftSubOne R 0 (simplexChain R (pointSimplex (0 : ℝ))) := by
  rw [d_segment]
  simp only [shiftSubOne, LinearMap.sub_apply, LinearMap.id_apply]
  erw [map_simplexChain]
  congr 2
  ext t
  simp [pointSimplex, shift]

theorem d_loop :
    ((singularChainsOver R (AddCircle (1 : ℝ))).d 1 0).hom (simplexChain R loop) = 0 := by
  rw [loop, ← map_simplexChain]
  erw [← map_proj_d]
  erw [d_segment_eq]
  exact map_proj_shiftSubOne _

/-- Above degree one every cycle of the circle is a boundary. -/
theorem exists_d_eq_of_two_le {z : (singularChainsOver R (AddCircle (1 : ℝ))).X (n + 2)}
    (h : ((singularChainsOver R (AddCircle (1 : ℝ))).d (n + 2) (n + 1)).hom z = 0) :
    ∃ w, ((singularChainsOver R (AddCircle (1 : ℝ))).d (n + 3) (n + 2)).hom w = z := by
  obtain ⟨z', rfl⟩ := map_proj_surjective z
  erw [← map_proj_d (n := n + 1)] at h
  obtain ⟨u, hu⟩ := map_proj_eq_zero h
  have hu0 : ((singularChainsOver R ℝ).d (n + 1) n).hom u = 0 := by
    refine shiftSubOne_injective ?_
    rw [← shiftSubOne_d, hu]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((singularChainsOver R ℝ).d_comp_d (n + 2) (n + 1) n)) z'
  obtain ⟨v, rfl⟩ := exists_d_eq_of_d_eq_zero hu0
  obtain ⟨w, hw⟩ := exists_d_eq_of_d_eq_zero (n := n + 1)
    (u := z' - shiftSubOne R (n + 2) v) (by rw [map_sub, shiftSubOne_d, hu, sub_self])
  refine ⟨((map R proj).f (n + 3)).hom w, ?_⟩
  erw [← map_proj_d (n := n + 2), hw, map_sub, map_proj_shiftSubOne, sub_zero]

/-- Every 1-cycle of the circle is homologous to a multiple of the loop. -/
theorem exists_d_eq_sub_loop {z : (singularChainsOver R (AddCircle (1 : ℝ))).X 1}
    (h : ((singularChainsOver R (AddCircle (1 : ℝ))).d 1 0).hom z = 0) :
    ∃ (a : R) (w : _), ((singularChainsOver R (AddCircle (1 : ℝ))).d 2 1).hom w
      = z - a • simplexChain R loop := by
  obtain ⟨z', rfl⟩ := map_proj_surjective z
  erw [← map_proj_d (n := 0)] at h
  obtain ⟨u, hu⟩ := map_proj_eq_zero h
  obtain ⟨v, hv⟩ := exists_d_eq_sub_augmentation u
  let a := augmentation R ℝ u
  obtain ⟨w, hw⟩ := exists_d_eq_of_d_eq_zero (n := 0)
    (u := z' - shiftSubOne R 1 v - a • simplexChain R (segment 0 1)) (by
      rw [map_sub, map_sub, map_smul, shiftSubOne_d]
      erw [hv, d_segment_eq]
      rw [map_sub, map_smul, hu]
      abel)
  refine ⟨a, ((map R proj).f 2).hom w, ?_⟩
  erw [← map_proj_d (n := 1), hw]
  rw [map_sub, map_sub, map_smul, map_proj_shiftSubOne, sub_zero]
  erw [map_simplexChain]
  rfl

/-- No non-zero multiple of the loop bounds. -/
theorem eq_zero_of_smul_loop {a : R} {w : (singularChainsOver R (AddCircle (1 : ℝ))).X 2}
    (h : ((singularChainsOver R (AddCircle (1 : ℝ))).d 2 1).hom w = a • simplexChain R loop) :
    a = 0 := by
  obtain ⟨w', rfl⟩ := map_proj_surjective w
  have hd' : ((map R proj).f 1).hom (((singularChainsOver R ℝ).d 2 1).hom w')
      = a • simplexChain R loop := (map_proj_d (n := 1) w').trans h
  have hs : ((map R proj).f 1).hom (simplexChain R (segment 0 1)) = simplexChain R loop :=
    map_simplexChain proj (segment 0 1)
  have h0 : ((map R proj).f 1).hom
      (((singularChainsOver R ℝ).d 2 1).hom w' - a • simplexChain R (segment 0 1)) = 0 := by
    rw [map_sub, map_smul, hs, hd', sub_self]
  obtain ⟨u, hu⟩ := map_proj_eq_zero h0
  have hdd : ((singularChainsOver R ℝ).d 1 0).hom (((singularChainsOver R ℝ).d 2 1).hom w') = 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((singularChainsOver R ℝ).d_comp_d 2 1 0)) w'
  have hd := congrArg ((singularChainsOver R ℝ).d 1 0).hom hu
  rw [shiftSubOne_d (n := 0), map_sub, map_smul, d_segment_eq, hdd] at hd
  have hz : shiftSubOne R 0 (((singularChainsOver R ℝ).d 1 0).hom u
      + a • simplexChain R (pointSimplex (0 : ℝ))) = 0 := by
    rw [map_add, map_smul, hd]
    simp
  have h1 := congrArg (augmentation R ℝ) (shiftSubOne_injective hz)
  rw [map_add, map_smul, augmentation_d, augmentation_simplexChain] at h1
  simpa using h1

/-- Every 0-chain of the circle is homologous to a multiple of the origin. -/
theorem exists_d_eq_sub_point (z : (singularChainsOver R (AddCircle (1 : ℝ))).X 0) :
    ∃ (a : R) (w : _), ((singularChainsOver R (AddCircle (1 : ℝ))).d 1 0).hom w
      = z - a • simplexChain R (pointSimplex (0 : AddCircle (1 : ℝ))) := by
  obtain ⟨u, rfl⟩ := map_proj_surjective z
  obtain ⟨v, hv⟩ := exists_d_eq_sub_augmentation u
  refine ⟨augmentation R ℝ u, ((map R proj).f 1).hom v, ?_⟩
  erw [← map_proj_d (n := 0), hv]
  rw [map_sub, map_smul]
  erw [map_simplexChain]
  rfl

/-- No non-zero multiple of a point bounds. -/
theorem eq_zero_of_smul_point {X : Type} [TopologicalSpace X] {a : R} {x : X}
    {w : (singularChainsOver R X).X 1}
    (h : ((singularChainsOver R X).d 1 0).hom w = a • simplexChain R (pointSimplex x)) :
    a = 0 := by
  have h1 := congrArg (augmentation R X) h
  rw [augmentation_d, map_smul, augmentation_simplexChain] at h1
  simpa using h1.symm

end Canon.CircleHomology

end
