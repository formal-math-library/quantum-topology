import Canon.Models.PuncturedEuclideanTools
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MayerVietorisExact Set

namespace PuncturedEuclidean

variable (R : Type u) [CommRing R]

section Step

variable (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The complement `{(v, t) : v ≠ 0 ∨ s t < 0}` of the closed half-line `{(0, t) : s t ≥ 0}` in
`F × ℝ`. -/
def slit (s : ℝ) : Set (F × ℝ) := {p | p.1 ≠ 0 ∨ s * p.2 < 0}

variable {F}

omit [NormedSpace ℝ F] in
/-- `slit s` is open. -/
theorem isOpen_slit (s : ℝ) : IsOpen (slit F s) :=
  (isOpen_ne_fun continuous_fst continuous_const).union
    (isOpen_lt (continuous_const.mul continuous_snd) continuous_const)

/-- For `s * s = 1`, `slit s` is star-convex about `(0, -s)`, hence contractible. -/
theorem contractible_slit {s : ℝ} (hs : s * s = 1) : ContractibleSpace (slit F s) := by
  refine StarConvex.contractibleSpace (x := ((0 : F), -s)) ?_
    ⟨((0 : F), -s), Or.inr (by linarith)⟩
  intro y hy a b ha hb hab
  change (a • ((0 : F), -s) + b • y).1 ≠ 0 ∨ s * (a • ((0 : F), -s) + b • y).2 < 0
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, zero_add,
    smul_eq_mul]
  have he : s * (a * -s + b * y.2) = -(a * (s * s)) + b * (s * y.2) := by ring
  rcases eq_or_lt_of_le hb with rfl | hb'
  · refine Or.inr ?_
    rw [he, hs]
    linarith
  · rcases hy with h | h
    · exact Or.inl (smul_ne_zero hb'.ne' h)
    · refine Or.inr ?_
      rw [he, hs]
      nlinarith [mul_pos hb' (neg_pos.2 h)]

omit [NormedSpace ℝ F] in
/-- `slit s` does not contain `0`. -/
theorem slit_subset (s : ℝ) : slit F s ⊆ ({0}ᶜ : Set (F × ℝ)) := by
  rintro p (h | h) rfl
  · exact h rfl
  · rw [Prod.snd_zero, mul_zero] at h
    exact lt_irrefl 0 h

/-- For `T ⊆ S`, the trace of `T` on the subspace `S` is homeomorphic to `T`. -/
def traceHomeo {X : Type u} [TopologicalSpace X] {S T : Set X} (h : T ⊆ S) :
    ↥(Subtype.val ⁻¹' T : Set S) ≃ₜ T where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, h y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The trace `U_s` of `slit s` on `F × ℝ ∖ 0`. -/
abbrev half (s : ℝ) : Set ↥({0}ᶜ : Set (F × ℝ)) := Subtype.val ⁻¹' slit F s

/-- For `s * s = 1`, `U_s` is contractible. -/
theorem contractible_half {s : ℝ} (hs : s * s = 1) : ContractibleSpace (half (F := F) s) :=
  have := contractible_slit (F := F) hs
  (traceHomeo (slit_subset s)).contractibleSpace

omit [NormedSpace ℝ F] in
/-- `U₊` and `U₋` are open and cover `F × ℝ ∖ 0`. -/
theorem half_cover : interior (half (F := F) 1) ∪ interior (half (-1)) = univ := by
  refine interior_union_of_isOpen ((isOpen_slit 1).preimage continuous_subtype_val)
    ((isOpen_slit (-1)).preimage continuous_subtype_val) (eq_univ_of_forall fun x => ?_)
  by_cases h : x.1.1 = 0
  · have h2 : x.1.2 ≠ 0 := fun h2 => x.2 (Prod.ext h h2)
    rcases lt_or_gt_of_ne h2 with h2 | h2
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · exact Or.inl (Or.inl h)

omit [NormedSpace ℝ F] in
/-- A point of `U₊ ∩ U₋` has nonzero first coordinate. -/
theorem fst_ne_zero_of_mem {x : ↥({0}ᶜ : Set (F × ℝ))} (hx : x ∈ half 1 ∩ half (-1)) :
    x.1.1 ≠ 0 := by
  rcases hx with ⟨h1 | h1, h2 | h2⟩
  exacts [h1, h1, h2, absurd h1 (by linarith [show -1 * x.1.2 < 0 from h2])]

/-- `U₊ ∩ U₋ → F ∖ 0`, `(v, t) ↦ v`. -/
def interProj : C(↥(half (F := F) 1 ∩ half (-1)), ↥({0}ᶜ : Set F)) :=
  ⟨fun x => ⟨x.1.1.1, fst_ne_zero_of_mem x.2⟩,
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩

/-- `F ∖ 0 → U₊ ∩ U₋`, `v ↦ (v, 0)`. -/
def interIncl : C(↥({0}ᶜ : Set F), ↥(half (F := F) 1 ∩ half (-1))) :=
  ⟨fun v => ⟨⟨(v.1, 0), fun h => v.2 (congrArg Prod.fst h)⟩, Or.inl v.2, Or.inl v.2⟩,
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _⟩

/-- The homotopy `(v, τ t)` from `(v, t) ↦ (v, 0)` to the identity of `U₊ ∩ U₋`. -/
def interHomotopy : ContinuousMap.Homotopy (interIncl.comp interProj)
    (ContinuousMap.id ↥(half (F := F) 1 ∩ half (-1))) where
  toFun p :=
    have h := fst_ne_zero_of_mem (x := p.2.1) p.2.2
    ⟨⟨(p.2.1.1.1, (p.1 : ℝ) * p.2.1.1.2), fun h' => h (congrArg Prod.fst h')⟩, Or.inl h, Or.inl h⟩
  continuous_toFun := by
    have hv : Continuous fun p : unitInterval × ↥(half (F := F) 1 ∩ half (-1)) => p.2.1.1 :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    exact (((continuous_fst.comp hv).prodMk ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_snd.comp hv))).subtype_mk _).subtype_mk _
  map_zero_left x := Subtype.ext <| Subtype.ext <| Prod.ext rfl (zero_mul _)
  map_one_left x := Subtype.ext <| Subtype.ext <| Prod.ext rfl (one_mul _)

end Step

section StepHomology

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The map `H_k(U_s; R) → H_k(F × ℝ; R)` induced by the inclusion. -/
abbrev halfToSpace (s : ℝ) (k : ℕ) : H R k ↥(half (F := F) s) ⟶ H R k (F × ℝ) :=
  (FR R k).map (TopCat.ofHom ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩)

/-- The map `H_k(U₊ ∩ U₋; R) → H_k(F × ℝ; R)` induced by the inclusion. -/
abbrev interToSpace (k : ℕ) : H R k ↥(half (F := F) 1 ∩ half (-1)) ⟶ H R k (F × ℝ) :=
  (FR R k).map (TopCat.ofHom ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_subtype_val⟩)

/-- For `s * s = 1`, `H_k(U_s; R) → H_k(F × ℝ; R)` is injective: both spaces are contractible. -/
theorem injective_halfToSpace {s : ℝ} (hs : s * s = 1) (k : ℕ) :
    Function.Injective (halfToSpace R (F := F) s k).hom :=
  have := contractible_half (F := F) hs
  (bijective_of_contractible R _ k).1

/-- The kernel of the Mayer–Vietoris map `H_k(U₊ ∩ U₋) → H_k(U₊) × H_k(U₋)` is the kernel of
`H_k(U₊ ∩ U₋) → H_k(F × ℝ)`. -/
theorem ker_mvDiff (k : ℕ) :
    LinearMap.ker (mvDiff R (half (F := F) 1) (half (-1)) k) =
      LinearMap.ker (interToSpace R (F := F) k).hom := by
  have e1 : inclH R k (Set.inter_subset_left (s := half (F := F) 1) (t := half (-1))) ≫
      halfToSpace R 1 k = interToSpace R k := by
    rw [← Functor.map_comp]
    rfl
  have e2 : inclH R k (Set.inter_subset_right (s := half (F := F) 1) (t := half (-1))) ≫
      halfToSpace R (-1) k = interToSpace R k := by
    rw [← Functor.map_comp]
    rfl
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    have h1 : (inclH R k (Set.inter_subset_left (s := half (F := F) 1) (t := half (-1)))).hom x
        = 0 := congrArg Prod.fst h
    rw [← e1]
    exact (congrArg (halfToSpace R 1 k).hom h1).trans (map_zero _)
  · intro h
    have h1 := injective_halfToSpace R (F := F) (s := 1) (by norm_num) k
      (((congrArg (fun φ => ModuleCat.Hom.hom φ x) e1).trans h).trans (map_zero _).symm)
    have h2 := injective_halfToSpace R (F := F) (s := -1) (by norm_num) k
      (((congrArg (fun φ => ModuleCat.Hom.hom φ x) e2).trans h).trans (map_zero _).symm)
    refine Prod.ext h1 ?_
    exact (congrArg Neg.neg h2).trans neg_zero

/-- The suspension step, in positive degrees: `K_{j+1}(F × ℝ) ≃ K_j(F)`, where
`K_j(V) = ker(H_j(V ∖ 0; R) → H_j(V; R))`. It is the Mayer–Vietoris connecting map of
`U₊ ∪ U₋ = F × ℝ ∖ 0`, followed by the retraction `U₊ ∩ U₋ → F ∖ 0`. -/
def kerEquivSucc (j : ℕ) :
    K R ({0}ᶜ : Set (F × ℝ)) (j + 1) ≃ₗ[R] K R ({0}ᶜ : Set F) j := by
  have := contractible_half (F := F) (s := 1) (by norm_num)
  have := contractible_half (F := F) (s := -1) (by norm_num)
  have hG := subsingleton_of_contractible R (X := F × ℝ) j.succ_ne_zero
  have hA := subsingleton_of_contractible R (X := half (F := F) 1) j.succ_ne_zero
  have hB := subsingleton_of_contractible R (X := half (F := F) (-1)) j.succ_ne_zero
  have htop : K R ({0}ᶜ : Set (F × ℝ)) (j + 1) = ⊤ :=
    eq_top_iff.2 fun x _ => LinearMap.mem_ker.2 (Subsingleton.elim _ _)
  have hinj : Function.Injective (mvδ R (half (F := F) 1) (half (-1)) half_cover j) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨b, rfl⟩ := ((mv_exact_space R _ _ half_cover j) a).1 ha
    rw [Subsingleton.elim b 0, map_zero]
  have hr : LinearMap.range (mvδ R (half (F := F) 1) (half (-1)) half_cover j) =
      LinearMap.ker (interToSpace R (F := F) j).hom :=
    (LinearMap.exact_iff.1 (mv_exact_inter R _ _ half_cover j)).symm.trans (ker_mvDiff R j)
  have hP := bijective_of_section R (interProj (F := F)) interIncl
    (ContinuousMap.Homotopic.refl _) ⟨interHomotopy⟩ j
  have hsq : (FR R j).map (TopCat.ofHom interProj) ≫ toSpace R j ({0}ᶜ : Set F) =
      interToSpace R j ≫ (FR R j).map (TopCat.ofHom (ContinuousMap.fst (α := F) (β := ℝ))) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  refine (LinearEquiv.ofTop _ htop).trans ((LinearEquiv.ofInjective _ hinj).trans
    ((LinearEquiv.ofEq _ _ hr).trans (kerEquivOfSquare _ _ (LinearEquiv.ofBijective _ hP)
      ((FR R j).map (TopCat.ofHom (ContinuousMap.fst (α := F) (β := ℝ)))).hom
      (bijective_of_contractible R (ContinuousMap.fst (α := F) (β := ℝ)) j).1 ?_)))
  exact LinearMap.ext fun x => congrArg (fun φ => ModuleCat.Hom.hom φ x) hsq

/-- In degree `0`, for `F ≠ 0`: `K_0(F × ℝ) = ker(H_0(F × ℝ ∖ 0) → H_0(F × ℝ)) = 0`. Every class
is a sum of classes from `U₊` and `U₋`, each carried by the point `(v, 0)` of `U₊ ∩ U₋`. -/
theorem subsingleton_K_zero {v : F} (hv : v ≠ 0) :
    Subsingleton (K R ({0}ᶜ : Set (F × ℝ)) 0) := by
  have := contractible_half (F := F) (s := 1) (by norm_num)
  have := contractible_half (F := F) (s := -1) (by norm_num)
  let p : ↥({0}ᶜ : Set (F × ℝ)) := ⟨(v, 0), fun h => hv (congrArg Prod.fst h)⟩
  let pA : half (F := F) 1 := ⟨p, Or.inl hv⟩
  let pB : half (F := F) (-1) := ⟨p, Or.inl hv⟩
  have hzero : ∀ a : H R 0 ↥({0}ᶜ : Set (F × ℝ)),
      (toSpace R 0 ({0}ᶜ : Set (F × ℝ))).hom a = 0 → a = 0 := by
    intro a ha
    obtain ⟨⟨u, w⟩, rfl⟩ := mvSum_zero_surjective R _ _ (half_cover (F := F)) a
    obtain ⟨c, rfl⟩ :=
      (bijective_of_contractible R (ContinuousMap.const PUnit.{u + 1} pA) 0).2 u
    obtain ⟨d, rfl⟩ :=
      (bijective_of_contractible R (ContinuousMap.const PUnit.{u + 1} pB) 0).2 w
    have hs : mvSum R (half (F := F) 1) (half (-1)) 0
        (((FR R 0).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} pA))).hom c,
          ((FR R 0).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} pB))).hom d) =
        ((FR R 0).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} p))).hom (c + d) := by
      rw [mvSum, LinearMap.coprod_apply, point_toSpace_apply, point_toSpace_apply, map_add]
    rw [hs] at ha ⊢
    rw [point_toSpace_apply] at ha
    have hcd : c + d = 0 := (bijective_of_contractible R
      (ContinuousMap.const PUnit.{u + 1} ((v, 0) : F × ℝ)) 0).1 (ha.trans (map_zero _).symm)
    rw [hcd, map_zero]
  exact ⟨fun a b => Subtype.ext ((hzero a.1 a.2).trans (hzero b.1 b.2).symm)⟩

/-- In degree `0`, for `F = 0`: `K_0(ℝ) = ker(H_0(ℝ ∖ 0) → H_0(ℝ)) ≃ R`. Here `U₊` and `U₋` are
the two half-lines, `H_0(ℝ ∖ 0) ≃ H_0(pt) × H_0(pt)`, and the kernel is `{(c, -c)}`. -/
def kerZeroEquiv (hF : ∀ v : F, v = 0) : K R ({0}ᶜ : Set (F × ℝ)) 0 ≃ₗ[R] R := by
  have := contractible_half (F := F) (s := 1) (by norm_num)
  have := contractible_half (F := F) (s := -1) (by norm_num)
  have : IsEmpty ↥(half (F := F) 1 ∩ half (-1)) := ⟨fun x => fst_ne_zero_of_mem x.2 (hF _)⟩
  have hI := subsingleton_of_isEmpty R (X := ↥(half (F := F) 1 ∩ half (-1))) 0
  let pA : half (F := F) 1 :=
    ⟨⟨((0 : F), -1), fun h => absurd (congrArg Prod.snd h) (by norm_num)⟩, Or.inr (by norm_num)⟩
  let pB : half (F := F) (-1) :=
    ⟨⟨((0 : F), 1), fun h => absurd (congrArg Prod.snd h) (by norm_num)⟩, Or.inr (by norm_num)⟩
  let J := (FR R 0).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} pA.1.1))
  have hJ : (FR R 0).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} pB.1.1)) = J :=
    map_eq_of_homotopic R (homotopic_of_contractible _ _) 0
  have hJi : Function.Injective J.hom := (bijective_of_contractible R _ 0).1
  have hmv : Function.Bijective (mvSum R (half (F := F) 1) (half (-1)) 0) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, mvSum_zero_surjective R _ _ half_cover⟩
    obtain ⟨y, rfl⟩ := ((mv_exact_mid R _ _ half_cover 0) x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  let e := ((LinearEquiv.ofBijective _
    (bijective_of_contractible R (ContinuousMap.const PUnit.{u + 1} pA) 0)).prodCongr
    (LinearEquiv.ofBijective _
      (bijective_of_contractible R (ContinuousMap.const PUnit.{u + 1} pB) 0))).trans
    (LinearEquiv.ofBijective _ hmv)
  let Φ := (toSpace R 0 ({0}ᶜ : Set (F × ℝ))).hom ∘ₗ e.toLinearMap
  have hΦ : ∀ c d, Φ (c, d) = J.hom (c + d) := by
    intro c d
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.prodCongr_apply, LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply,
      LinearEquiv.ofBijective_apply, mvSum, LinearMap.coprod_apply, point_toSpace_apply,
      point_toSpace_apply, map_add,
      point_toSpace_apply, point_toSpace_apply, hJ, map_add]
  let ψ : H R 0 PUnit.{u + 1} →ₗ[R] LinearMap.ker Φ :=
    LinearMap.codRestrict _ ((LinearMap.id).prod (-LinearMap.id)) fun c => by
      show Φ (c, -c) = 0
      rw [hΦ, add_neg_cancel, map_zero]
  have hψ : Function.Bijective ψ := by
    refine ⟨fun c c' h => congrArg (fun z : LinearMap.ker Φ => z.1.1) h, fun z => ⟨z.1.1, ?_⟩⟩
    have h0 : z.1.1 + z.1.2 = 0 := hJi ((hΦ z.1.1 z.1.2).symm.trans
      ((LinearMap.mem_ker.1 z.2).trans (map_zero _).symm))
    exact Subtype.ext (Prod.ext rfl (eq_neg_of_add_eq_zero_right h0).symm)
  exact (kerEquivOfSquare Φ _ e LinearMap.id Function.injective_id
    (LinearMap.id_comp _).symm).symm.trans ((LinearEquiv.ofBijective ψ hψ).symm.trans
      (pointEquiv R))

end StepHomology

section Induction

variable (R : Type) [CommRing R]

/-- A continuous linear equivalence `φ : V ≃ W` of real normed spaces gives
`K_j(V) ≃ K_j(W)`, where `K_j(V) = ker(H_j(V ∖ 0; R) → H_j(V; R))`. -/
def kerEquivOfCLE {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (φ : V ≃L[ℝ] W) (j : ℕ) :
    K R ({0}ᶜ : Set V) j ≃ₗ[R] K R ({0}ᶜ : Set W) j := by
  let f : C(↥({0}ᶜ : Set V), ↥({0}ᶜ : Set W)) :=
    ⟨fun x => ⟨φ x.1, fun h => x.2 (φ.map_eq_zero_iff.1 h)⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(↥({0}ᶜ : Set W), ↥({0}ᶜ : Set V)) :=
    ⟨fun y => ⟨φ.symm y.1, fun h => y.2 (φ.symm.map_eq_zero_iff.1 h)⟩,
      (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hfg : f.comp g = ContinuousMap.id _ :=
    ContinuousMap.ext fun y => Subtype.ext (φ.apply_symm_apply y.1)
  have hgf : g.comp f = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => Subtype.ext (φ.symm_apply_apply x.1)
  have hf : Function.Bijective ((FR R j).map (TopCat.ofHom f)).hom := by
    refine bijective_of_section R f g ?_ ?_ j
    · rw [hfg]
    · rw [hgf]
  have hsq : (FR R j).map (TopCat.ofHom f) ≫ toSpace R j ({0}ᶜ : Set W) =
      toSpace R j ({0}ᶜ : Set V) ≫ (FR R j).map (TopCat.ofHom ⟨φ, φ.continuous⟩) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  exact kerEquivOfSquare _ _ (LinearEquiv.ofBijective _ hf) _
    (bijective_of_contractible R ⟨φ, φ.continuous⟩ j).1
    (LinearMap.ext fun x => congrArg (fun φ => ModuleCat.Hom.hom φ x) hsq)

/-- For a finite-dimensional real normed space `F` of dimension `n`, the kernel
`K_j(F) = ker(H_j(F ∖ 0; R) → H_j(F; R))` is `R` for `j + 1 = n` and zero otherwise: the reduced
homology of the sphere `S^{n-1}`. By induction on `n`, through `F ≃ ℝ^{n-1} × ℝ`. -/
theorem kerComputation (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F], Module.finrank ℝ F = n → ∀ j,
      (j + 1 = n → Nonempty (K R ({0}ᶜ : Set F) j ≃ₗ[R] R)) ∧
        (j + 1 ≠ n → Subsingleton (K R ({0}ᶜ : Set F) j)) := by
  induction n with
  | zero =>
    intro F _ _ _ hF j
    have h0 := finrank_zero_iff_forall_zero.1 hF
    have : IsEmpty ↥({0}ᶜ : Set F) := ⟨fun x => x.2 (h0 x.1)⟩
    have := subsingleton_of_isEmpty R (X := ↥({0}ᶜ : Set F)) j
    exact ⟨fun h => absurd h j.succ_ne_zero,
      fun _ => ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩⟩
  | succ n ih =>
    intro F _ _ _ hF j
    have hG : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ) = n + 1 := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    let ε := kerEquivOfCLE R (ContinuousLinearEquiv.ofFinrankEq (hF.trans hG.symm)) j
    rcases j with _ | j
    · rcases n with _ | n
      · exact ⟨fun _ => ⟨ε.trans (kerZeroEquiv R
          (finrank_zero_iff_forall_zero.1 finrank_euclideanSpace_fin))⟩, fun h => absurd rfl h⟩
      · refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
        have : Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) :=
          Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
        obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (n + 1)))
        have := subsingleton_K_zero R hv
        exact ε.toEquiv.subsingleton
    · obtain ⟨h1, h2⟩ := ih (EuclideanSpace ℝ (Fin n)) finrank_euclideanSpace_fin j
      let ε' := ε.trans (kerEquivSucc R j)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨e⟩ := h1 (by omega)
        exact ⟨ε'.trans e⟩
      · have := h2 (by omega)
        exact ε'.toEquiv.subsingleton

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The local computation in degree `n`: for a real normed space `F` of dimension `n`,
`H_n(F, F ∖ 0; R) ≃ R`. -/
def localEquiv {n : ℕ} (hF : Module.finrank ℝ F = n) :
    TopPair.singularHomology R (pair ({0}ᶜ : Set F)) n ≃ₗ[R] R := by
  rcases n with _ | j
  · have h0 := finrank_zero_iff_forall_zero.1 hF
    have hS : ({0}ᶜ : Set F) = ∅ := eq_empty_of_forall_notMem fun x hx => hx (h0 x)
    exact (relZeroEquivOfEmpty R _ hS).symm.trans ((LinearEquiv.ofBijective _
      (bijective_of_contractible R (ContinuousMap.const F PUnit.unit) 0)).trans (pointEquiv R))
  · exact (relEquivKer R _ j).trans (Classical.choice ((kerComputation R (j + 1) F hF j).1 rfl))

/-- The local homology `H_k(F, F ∖ 0; R)` of a real normed space `F` of dimension `n` vanishes
in every degree `k ≠ n`. -/
theorem subsingleton_LH {n k : ℕ} (hF : Module.finrank ℝ F = n) (hk : k ≠ n) :
    Subsingleton (TopPair.singularHomology R (pair ({0}ᶜ : Set F)) k) := by
  rcases k with _ | j
  · have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : F)
    refine subsingleton_rel_zero R _ fun y => ?_
    obtain ⟨c, rfl⟩ := (bijective_of_contractible R (ContinuousMap.const PUnit.{1} v) 0).2 y
    exact ⟨_, point_toSpace_apply R (⟨v, hv⟩ : ↥({0}ᶜ : Set F)) 0 c⟩
  · exact subsingleton_rel_succ R _ j ((kerComputation R n F hF j).2 (by omega))

/-- `VanishesAbove R n {0}` for a real normed space `F` of dimension `n`: every class of
`H_i(F, F ∖ 0; R)` with `i > n` is zero. -/
theorem vanishesAbove {n : ℕ} (hF : Module.finrank ℝ F = n) :
    ∀ i, n < i → ∀ a : TopPair.singularHomology R (pair ({0}ᶜ : Set F)) i, a = 0 :=
  fun _ hi a => (subsingleton_LH R hF hi.ne').elim a 0

/-- `LocalComputation R n`: `H_n(ℝⁿ, ℝⁿ ∖ 0; R)` is free of rank one, with a generator `μ`
(`r ↦ r • μ` is a bijection `R ≃ H_n(ℝⁿ, ℝⁿ ∖ 0; R)`). -/
theorem localComputation (n : ℕ) :
    ∃ μ : TopPair.singularHomology R (pair ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) n,
      Function.Bijective (LinearMap.toSpanSingleton R _ μ) := by
  let e := localEquiv R (F := EuclideanSpace ℝ (Fin n)) finrank_euclideanSpace_fin
  refine ⟨e.symm 1, ?_⟩
  have h : LinearMap.toSpanSingleton R _ (e.symm 1) = e.symm.toLinearMap :=
    LinearMap.ext_ring (LinearMap.toSpanSingleton_apply_one R _ _)
  rw [h]
  exact e.symm.bijective

end Induction

end PuncturedEuclidean
