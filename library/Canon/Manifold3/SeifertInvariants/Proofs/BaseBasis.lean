/-
A basis of the base less the centres of the tubes.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertSphere.EndLoops
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.NormalSurfaces.SeifertClass.RelatorsData
import Canon.Manifold3.SeifertInvariants.Proofs.Complement
import Mathlib.Analysis.Convex.Contractible

/-!
# A basis of the base less the centres

The centres lie at `0, …, r` in one chart `J` of the base. Outside the disc of radius `r + 2` the
group is free on the generators of the surface, and with the lassos in the chart it gives a free
basis of the base less all centres: every end is read counterclockwise in `J`, the lassos round
`0, …, r - 1` are exactly the cones and the lasso round `r` is the inverse relator of the base
conjugated by that of the surface.

## Main results

* `NormalSurfaces.SeifertClass.exists_basis_of_outer`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Metric Topology FundamentalGroup
open Canon.AxisPunctures (complement base lasso endWord prod_lasso bijective_lift_lasso)

noncomputable section

namespace NormalSurfaces.SeifertClass

/-- The generators of the surface among those of the base. -/
def surfaceGenHom (ε : Bool) (g r : ℕ) : FreeGroup (Gen ε g 0) →* FreeGroup (Gen ε g r) :=
  FreeGroup.map (Sum.map Fin.elim0 id)

/-- The relator of the surface among the generators of the base. -/
theorem surfaceGenHom_surfaceWord (ε : Bool) (g r : ℕ) :
    surfaceGenHom ε g r (surfaceWord ε g 0) = surfaceWord ε g r := by
  cases ε <;> simp [surfaceWord, surfaceGenHom, map_list_prod, List.map_map, Function.comp_def]

/-- The plane less a disc is the circle times a half line. -/
def annulusHomeomorph (R : ℝ) (hR : 0 ≤ R) : {z : ℂ // R < ‖z‖} ≃ₜ Circle × Ioi R where
  toFun z := (⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (hR.trans_lt z.2).ne']⟩,
    ⟨‖(z : ℂ)‖, z.2⟩)
  invFun p := ⟨((p.2 : ℝ) : ℂ) * p.1, by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hR.trans p.2.2.le)]
    exact p.2.2⟩
  left_inv z := Subtype.ext <| by
    show ((‖(z : ℂ)‖ : ℝ) : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = z
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hR.trans_lt z.2).ne')]
  right_inv p := by
    have h : ‖((p.2 : ℝ) : ℂ) * p.1‖ = p.2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hR.trans p.2.2.le)]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext h)
    show ((p.2 : ℝ) : ℂ) * p.1 / (‖((p.2 : ℝ) : ℂ) * p.1‖ : ℂ) = p.1
    rw [h, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (hR.trans_lt p.2.2).ne')]
  continuous_toFun := by
    refine (Continuous.subtype_mk ?_ _).prodMk (Continuous.subtype_mk (by fun_prop) _)
    exact (continuous_subtype_val).div (by fun_prop)
      fun z => Complex.ofReal_ne_zero.2 (hR.trans_lt z.2).ne'
  continuous_invFun := by fun_prop

/-- **A path to a point of a large circle** carries the product of the lassos to that circle. -/
theorem exists_path_rim (r : ℕ) (rim : C(Circle, complement (r + 1)))
    (hrim : ∀ z, (rim z : ℂ) = ((r : ℕ) + 5) * (z : ℂ)) :
    ∃ d : Path (base (r + 1)) (rim 1),
      fundamentalGroupMulEquivOfPath d (List.ofFn (lasso (r + 1))).prod = circleClass rim := by
  have hexp : ∀ t : ℝ, (Circle.exp (2 * Real.pi * t) : ℂ) =
      Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := fun t => Circle.coe_exp _
  have hn : ((r : ℝ) + 5)⁻¹ * (((r + 1 : ℕ) : ℝ) + 4) ≤ 1 := le_of_eq (by
    push_cast; field_simp; ring)
  have : PathConnectedSpace (complement (r + 1)) := pathConnectedSpace_complement _
  let c : Path (rim 1) (base (r + 1)) := PathConnectedSpace.somePath _ _
  obtain ⟨a, ha⟩ := Manifold3.exists_transport_endCircle_eq_conj none (n := r + 1)
    (inv_pos.2 (by positivity : (0 : ℝ) < r + 5)) hn rim
    (fun t => by rw [hrim, hexp]; simp [Canon.AxisPunctures.endPoint]) c
    (circleClass (ContinuousMap.id Circle))
  rw [Circle.fundamentalGroupEquiv_circleClass_id, toAdd_ofAdd, zpow_one] at ha
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath a)
  refine ⟨l.trans c.symm, ?_⟩
  rw [fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_loop, hl, prod_lasso,
    MulAut.conj_apply]
  show fundamentalGroupMulEquivOfPath c.symm (a * endWord none * a⁻¹) = _
  rw [← ha, fundamentalGroupMulEquivOfPath_symm_apply]
  rfl

variable {B : Type*} [TopologicalSpace B] [T2Space B] {J : ℂ → B} {ε : Bool} {g r : ℕ}

/-- The base less the centres. -/
abbrev centresCompl (J : ℂ → B) (r : ℕ) : Set B := (range fun k : Fin (r + 1) => J (k : ℕ))ᶜ

/-- The base less a disc round all centres. -/
abbrev outerPart (J : ℂ → B) (r : ℕ) : Set B := (J '' closedBall 0 (r + 2))ᶜ

omit [TopologicalSpace B] [T2Space B] in
/-- The outer part avoids the centres. -/
theorem outerPart_subset_centresCompl : outerPart J r ⊆ centresCompl J r := by
  rintro b hb ⟨k, rfl⟩
  refine hb ⟨_, ?_, rfl⟩
  have : ((k : ℕ) : ℝ) ≤ r := Nat.cast_le.2 (Nat.le_of_lt_succ k.2)
  rw [mem_closedBall_zero_iff, Complex.norm_natCast]
  linarith

/-- The plane less the first points of the axis in the base less the centres. -/
def centresMap (hJc : Continuous J) (hJi : Function.Injective J) (r : ℕ) :
    C(complement (r + 1), ↥(centresCompl J r)) :=
  ⟨fun z => ⟨J z, fun ⟨k, hk⟩ => z.2 k (hJi hk).symm⟩, by fun_prop⟩

omit [T2Space B] in
/-- **The overlap of chart and outer part is an annulus**: a large circle of the chart generates
its group. -/
theorem exists_overlap_circle (hJ : IsOpenEmbedding J) {U V : Set ↥(centresCompl J r)}
    (hU : U = {b : ↥(centresCompl J r) | (b : B) ∈ range J})
    (hV : V = {b : ↥(centresCompl J r) | (b : B) ∈ outerPart J r})
    (kU : C(↥U, complement (r + 1)))
    (hkU' : ∀ b : ↥U, J (kU b) = ((b : ↥(centresCompl J r)) : B)) :
    ∃ j : C(Circle, ↥(U ∩ V)),
      (∀ z, (((j z : ↥(U ∩ V)) : ↥(centresCompl J r)) : B) = J (((r : ℕ) + 5) * (z : ℂ))) ∧
      Surjective (map j 1) ∧ IsPathConnected (U ∩ V) := by
  subst hU hV
  let jU : C(complement (r + 1), ↥(centresCompl J r)) := centresMap hJ.continuous hJ.injective r
  let U : Set ↥(centresCompl J r) := {b | (b : B) ∈ range J}
  let V : Set ↥(centresCompl J r) := {b | (b : B) ∈ outerPart J r}
  have hjU : ∀ z, jU z ∈ U := fun z => ⟨z, rfl⟩
  have hkU : jU.comp kU = ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext fun b =>
    Subtype.ext (hkU' b)
  -- the overlap is an annulus
  have hk : ∀ k : Fin (r + 1), ‖(((k : ℕ) : ℂ))‖ < (r : ℝ) + 2 := fun k => by
    have : ((k : ℕ) : ℝ) ≤ r := Nat.cast_le.2 (Nat.le_of_lt_succ k.2)
    rw [Complex.norm_natCast]
    linarith
  have hout : ∀ z : ℂ, (r : ℝ) + 2 < ‖z‖ → z ∈ complement (r + 1) := fun z hz k e =>
    (hk k).not_ge (e ▸ hz.le)
  let eW : {z : ℂ // (r : ℝ) + 2 < ‖z‖} ≃ₜ ↥(U ∩ V) :=
    { toFun := fun z => ⟨jU ⟨z, hout z z.2⟩, hjU _, fun ⟨w, hw, e⟩ => by
        rw [hJ.injective e, mem_closedBall_zero_iff] at hw
        exact z.2.not_ge hw⟩
      invFun := fun b => ⟨kU ⟨b.1, b.2.1⟩, lt_of_not_ge fun h => b.2.2
        ⟨_, mem_closedBall_zero_iff.2 h,
          hkU' ⟨b.1, b.2.1⟩⟩⟩
      left_inv := fun z => Subtype.ext (hJ.injective
        (hkU' ⟨jU ⟨z, hout z z.2⟩, hjU _⟩))
      right_inv := fun b => Subtype.ext (DFunLike.congr_fun hkU ⟨b.1, b.2.1⟩)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hr2 : (0 : ℝ) ≤ (r : ℝ) + 2 := by positivity
  let A := ((annulusHomeomorph _ hr2).symm.trans eW)
  have : ContractibleSpace (Ioi ((r : ℝ) + 2)) :=
    (convex_Ioi _).contractibleSpace ⟨r + 3, by simp; norm_num⟩
  let s₀ : Ioi ((r : ℝ) + 2) := ⟨r + 5, by simp; norm_num⟩
  let j : C(Circle, ↥(U ∩ V)) := (A : C(Circle × _, ↥(U ∩ V))).comp (sliceLeft s₀)
  have hj : ∀ z, (((j z : ↥(U ∩ V)) : ↥(centresCompl J r)) : B)
      = J (((r : ℕ) + 5) * (z : ℂ)) := fun z => by
    show J ((((r : ℝ) + 5 : ℝ) : ℂ) * (z : ℂ)) = _
    push_cast
    rfl
  have hjsurj : Surjective (map j 1) := by
    intro c
    obtain ⟨d, hd⟩ := (map_homeomorph_bijective A ((1 : Circle), s₀)).2 c
    obtain ⟨a, rfl⟩ := (fstMulEquiv (1 : Circle) s₀).symm.surjective d
    exact ⟨a, (map_comp_apply _ _ _ a).trans hd⟩
  have hWc : IsPathConnected (U ∩ V) := by
    have : PathConnectedSpace ↥(U ∩ V) := A.surjective.pathConnectedSpace A.continuous
    exact isPathConnected_iff_pathConnectedSpace.2 this
  exact ⟨j, hj, hjsurj, hWc⟩

/-- Homomorphisms from the group of a union of two open parts agree if they agree on both. -/
theorem eq_of_isOpen_union {X : Type*} [TopologicalSpace X] {H : Type*} [Group H] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hUc : IsPathConnected U)
    (hVc : IsPathConnected V) (hWc : IsPathConnected (U ∩ V)) {x₀ : X} (hx : x₀ ∈ U ∩ V)
    {F F' : FundamentalGroup X x₀ →* H}
    (hFU : F.comp (map ⟨Subtype.val, continuous_subtype_val⟩ (⟨x₀, hx.1⟩ : U)) =
      F'.comp (map ⟨Subtype.val, continuous_subtype_val⟩ (⟨x₀, hx.1⟩ : U)))
    (hFV : F.comp (map ⟨Subtype.val, continuous_subtype_val⟩ (⟨x₀, hx.2⟩ : V)) =
      F'.comp (map ⟨Subtype.val, continuous_subtype_val⟩ (⟨x₀, hx.2⟩ : V))) : F = F' :=
  (existsUnique_monoidHom_of_isOpen_union hU hV hUV hUc hVc hWc hx.1 hx.2
    (F'.comp (map ⟨Subtype.val, continuous_subtype_val⟩ _))
    (F'.comp (map ⟨Subtype.val, continuous_subtype_val⟩ _)) fun c =>
      congrArg F' ((map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X))
        (ContinuousMap.inclusion inter_subset_left) (⟨x₀, hx⟩ : ↥(U ∩ V)) c).symm.trans
        (map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, X))
          (ContinuousMap.inclusion inter_subset_right) (⟨x₀, hx⟩ : ↥(U ∩ V)) c))).unique
    ⟨hFU, hFV⟩ ⟨rfl, rfl⟩

/-- Moved lassos are a free basis. -/
theorem bijective_lift_transport {n : ℕ} {x : complement n} (d : Path (base n) x) :
    Bijective (FreeGroup.lift fun k => fundamentalGroupMulEquivOfPath d (lasso n k)) := by
  have e : ⇑(FreeGroup.lift fun k => fundamentalGroupMulEquivOfPath d (lasso n k)) =
      fundamentalGroupMulEquivOfPath d ∘ FreeGroup.lift (lasso n) := by
    funext w
    exact DFunLike.congr_fun (FreeGroup.ext_hom _
      ((fundamentalGroupMulEquivOfPath d).toMonoidHom.comp (FreeGroup.lift (lasso n)))
      fun k => by simp) w
  rw [e]
  exact (fundamentalGroupMulEquivOfPath d).bijective.comp (bijective_lift_lasso _)

/-- Homomorphisms on the group of the circle agree if they agree on the class of the circle. -/
theorem eq_of_circleClass {H : Type*} [Group H] {F F' : FundamentalGroup Circle 1 →* H}
    (h : F (circleClass (ContinuousMap.id Circle)) = F' (circleClass (ContinuousMap.id Circle))) :
    F = F' := by
  refine MonoidHom.ext fun a => ?_
  obtain ⟨m, rfl⟩ := (Circle.fundamentalGroupEquiv 1).symm.surjective a
  have h' : F.comp (Circle.fundamentalGroupEquiv 1).symm.toMonoidHom =
      F'.comp (Circle.fundamentalGroupEquiv 1).symm.toMonoidHom := by
    refine MonoidHom.ext_mint ?_
    have e : (Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1) =
        circleClass (ContinuousMap.id Circle) := (MulEquiv.symm_apply_eq _).2
      Circle.fundamentalGroupEquiv_circleClass_id.symm
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e] using h
  exact DFunLike.congr_fun h' m

/-- A homeomorphism of a part of a space onto a space that maps back as the inclusion. -/
theorem exists_part_equiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {U : Set X}
    (i : C(Y, X)) (k : C(↥U, Y)) (hi : ∀ y, i y ∈ U) (hik : ∀ b, i (k b) = b)
    (hki : ∀ y, k ⟨i y, hi y⟩ = y) (x₀ : ↥U) :
    Surjective (map k x₀) ∧
      ∀ a, mapOfEq i (hik x₀) (map k x₀ a) =
        map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) x₀ a := by
  refine ⟨(map_homeomorph_bijective
    { toFun := k
      invFun := fun y => ⟨i y, hi y⟩
      left_inv := fun b => Subtype.ext (hik b)
      right_inv := hki
      continuous_toFun := k.continuous
      continuous_invFun := i.continuous.subtype_mk _ } _).2, fun a => ?_⟩
  induction a using Quotient.inductionOn with | _ γ => ?_
  refine (mapOfEq_mk i _ _).trans (congrArg (fun z => fromPath (Path.Homotopic.Quotient.mk z))
    (Path.ext (funext fun t => ?_)))
  exact hik (γ t)

/-- Van Kampen inverse to a homomorphism: compatible homomorphisms of the two parts to a group
that their images generate, and one back that gives both inclusions, give an isomorphism. -/
theorem exists_mulEquiv_of_isOpen_union {X : Type*} [TopologicalSpace X] {H : Type*} [Group H]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hUc : IsPathConnected U)
    (hVc : IsPathConnected V) (hWc : IsPathConnected (U ∩ V)) {x₀ : X} (hx : x₀ ∈ U ∩ V)
    (fU : FundamentalGroup ↥U ⟨x₀, hx.1⟩ →* H) (fV : FundamentalGroup ↥V ⟨x₀, hx.2⟩ →* H)
    (hfg : ∀ c, fU (map (ContinuousMap.inclusion inter_subset_left) (⟨x₀, hx⟩ : ↥(U ∩ V)) c) =
      fV (map (ContinuousMap.inclusion inter_subset_right) (⟨x₀, hx⟩ : ↥(U ∩ V)) c))
    (Φ : H →* FundamentalGroup X x₀)
    (hΦU : ∀ a, Φ (fU a) = map ⟨Subtype.val, continuous_subtype_val⟩ _ a)
    (hΦV : ∀ a, Φ (fV a) = map ⟨Subtype.val, continuous_subtype_val⟩ _ a)
    (hgen : ∀ h : H →* H, (∀ a, h (fU a) = fU a) → (∀ a, h (fV a) = fV a) →
      h = MonoidHom.id H) :
    ∃ ψ : FundamentalGroup X x₀ ≃* H, (∀ w, ψ.symm w = Φ w) ∧
      (∀ a, ψ (map ⟨Subtype.val, continuous_subtype_val⟩ _ a) = fU a) ∧
      ∀ a, ψ (map ⟨Subtype.val, continuous_subtype_val⟩ _ a) = fV a := by
  obtain ⟨Ψ, ⟨hΨU, hΨV⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union hU hV hUV hUc hVc hWc
    hx.1 hx.2 fU fV hfg
  have h₁ : Ψ.comp Φ = MonoidHom.id H := hgen _
    (fun a => (congrArg Ψ (hΦU a)).trans (DFunLike.congr_fun hΨU a))
    fun a => (congrArg Ψ (hΦV a)).trans (DFunLike.congr_fun hΨV a)
  have h₂ : Φ.comp Ψ = MonoidHom.id _ := eq_of_isOpen_union hU hV hUV hUc hVc hWc hx
    (MonoidHom.ext fun a => (congrArg Φ (DFunLike.congr_fun hΨU a)).trans (hΦU a))
    (MonoidHom.ext fun a => (congrArg Φ (DFunLike.congr_fun hΨV a)).trans (hΦV a))
  exact ⟨MonoidHom.toMulEquiv Ψ Φ h₂ h₁, fun _ => rfl, DFunLike.congr_fun hΨU,
    DFunLike.congr_fun hΨV⟩

/-- **Amalgam with the outer group**: lassos round `0, …, r` amalgamated with the group of the
surface along their product, the inverse relator, are free on the generators of the base. -/
theorem exists_outer_amalgam {A A' Γ : Type*} [Group A] [Group A'] [Group Γ]
    (l : Fin (r + 1) → A) (hl : Bijective (FreeGroup.lift l))
    (ψV : A' ≃* FreeGroup (Gen ε g 0)) {z : A'} (hz : ψV z = (surfaceWord ε g 0)⁻¹)
    (ιA : A →* Γ) (ιB : A' →* Γ) (hι : ιA (List.ofFn l).prod = ιB z) :
    ∃ (fA : A →* FreeGroup (Gen ε g r)) (fB : A' →* FreeGroup (Gen ε g r))
      (Φ : FreeGroup (Gen ε g r) →* Γ),
      fA (List.ofFn l).prod = fB z ∧ (∀ i : Fin r, fA (l i.castSucc) = FreeGroup.of (cone i)) ∧
      fA (l (Fin.last r)) = surfaceWord ε g r * (baseWord ε g r)⁻¹ * (surfaceWord ε g r)⁻¹ ∧
      (∀ a, Φ (fA a) = ιA a) ∧ (∀ a, Φ (fB a) = ιB a) ∧
      (∀ p, Φ (FreeGroup.of (Sum.inr p)) = ιB (ψV.symm (FreeGroup.of (Sum.inr p)))) ∧
      ∀ h : FreeGroup (Gen ε g r) →* FreeGroup (Gen ε g r),
        (∀ a, h (fA a) = fA a) → (∀ a, h (fB a) = fB a) → h = MonoidHom.id _ := by
  let P' : FreeGroup (Gen ε g r) := (List.ofFn fun i : Fin r => FreeGroup.of (cone i)).prod
  have hbase : baseWord ε g r = P' * surfaceWord ε g r := by
    rw [baseWord, ← List.ofFn_eq_map]
  let val : Fin (r + 1) → FreeGroup (Gen ε g r) :=
    Fin.lastCases (P'⁻¹ * (surfaceWord ε g r)⁻¹) fun i => FreeGroup.of (cone i)
  let L := MulEquiv.ofBijective _ hl
  let fA : A →* FreeGroup (Gen ε g r) :=
    (FreeGroup.lift val).comp L.symm.toMonoidHom
  have hfA : ∀ k, fA (l k) = val k := fun k => by
    have : L.symm (l k) = FreeGroup.of k := L.injective (by simp [L])
    simp [fA, this]
  let fB := (surfaceGenHom ε g r).comp ψV.toMonoidHom
  have hAB : fA (List.ofFn l).prod = fB z := by
    show _ = surfaceGenHom ε g r (ψV z)
    rw [hz, map_inv, surfaceGenHom_surfaceWord, map_list_prod, List.map_ofFn,
      List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    simp only [Function.comp_apply, hfA, val, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact mul_inv_cancel_left _ _
  let Φ : FreeGroup (Gen ε g r) →* Γ := FreeGroup.lift
    (Sum.elim (fun i => ιA (l i.castSucc)) fun p => ιB (ψV.symm (FreeGroup.of (Sum.inr p))))
  have hΦB : ∀ a, Φ (fB a) = ιB a := fun a => by
    obtain ⟨w, rfl⟩ := ψV.symm.surjective a
    show Φ (surfaceGenHom ε g r (ψV (ψV.symm w))) = _
    rw [MulEquiv.apply_symm_apply]
    exact DFunLike.congr_fun (FreeGroup.ext_hom (Φ.comp (surfaceGenHom ε g r))
      (ιB.comp ψV.symm.toMonoidHom) fun a => by
        rcases a with i | p
        · exact i.elim0
        · simp [Φ, surfaceGenHom]) w
  have hΦA : ∀ a, Φ (fA a) = ιA a := fun a => by
    obtain ⟨w, rfl⟩ := hl.2 a
    refine DFunLike.congr_fun (FreeGroup.ext_hom
      ((Φ.comp fA).comp (FreeGroup.lift l)) (ιA.comp (FreeGroup.lift l)) fun k => ?_) w
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    induction k using Fin.lastCases with
    | cast i => simp [hfA, val, Φ]
    | last =>
      have h1 := hΦB z
      rw [← hι, ← hAB, map_list_prod, map_list_prod, map_list_prod, List.map_ofFn,
        List.map_ofFn, List.map_ofFn, List.ofFn_succ', List.ofFn_succ'] at h1
      simp only [List.concat_eq_append, List.prod_append, List.prod_singleton,
        Function.comp_apply] at h1
      have h2 : ∀ i : Fin r, Φ (fA (l i.castSucc)) = ιA (l i.castSucc) := fun i => by
        simp [hfA, val, Φ]
      simp only [h2] at h1
      exact mul_left_cancel h1
  refine ⟨fA, fB, Φ, hAB, fun i => by simp [hfA, val], ?_, hΦA, hΦB,
    fun p => by simp [Φ], fun h h₁ h₂ => FreeGroup.ext_hom _ _ fun a => ?_⟩
  · rw [hfA, hbase]
    simp only [val, Fin.lastCases_last]
    group
  · rcases a with i | p
    · simpa [hfA, val] using h₁ (l i.castSucc)
    · simpa [fB, surfaceGenHom] using h₂ (ψV.symm (FreeGroup.of (Sum.inr p)))

/-- The chart part and the outer part of the base less the centres: two path-connected open parts
that cover it, and the coordinate of the chart on its part. -/
theorem exists_chart_part (hJ : IsOpenEmbedding J) (hconn : IsPathConnected (outerPart J r))
    {U V : Set ↥(centresCompl J r)}
    (hUdef : U = {b : ↥(centresCompl J r) | (b : B) ∈ range J})
    (hVdef : V = {b : ↥(centresCompl J r) | (b : B) ∈ outerPart J r}) :
    IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧ IsPathConnected U ∧ IsPathConnected V ∧
      ∃ kU : C(↥U, complement (r + 1)),
        ∀ b : ↥U, J (kU b) = ((b : ↥(centresCompl J r)) : B) := by
  subst hUdef hVdef
  let jU : C(complement (r + 1), ↥(centresCompl J r)) := centresMap hJ.continuous hJ.injective r
  let jV : C(↥(outerPart J r), ↥(centresCompl J r)) :=
    ContinuousMap.inclusion outerPart_subset_centresCompl
  let U : Set ↥(centresCompl J r) := {b | (b : B) ∈ range J}
  let kU : C(↥U, complement (r + 1)) := ⟨fun b => ⟨hJ.isEmbedding.toHomeomorph.symm ⟨b.1.1, b.2⟩, by
    intro k hk
    apply b.1.2
    refine ⟨k, ?_⟩
    show J (k : ℕ) = b.1.1
    rw [← hk]
    exact congrArg Subtype.val (hJ.isEmbedding.toHomeomorph.apply_symm_apply ⟨b.1.1, b.2⟩)⟩,
    by fun_prop⟩
  have hkU' : ∀ b : ↥U, J (kU b) = ((b : ↥(centresCompl J r)) : B) := fun b =>
    congrArg Subtype.val (hJ.isEmbedding.toHomeomorph.apply_symm_apply ⟨b.1.1, b.2⟩)
  have : PathConnectedSpace (complement (r + 1)) := pathConnectedSpace_complement _
  have : PathConnectedSpace ↥(outerPart J r) := isPathConnected_iff_pathConnectedSpace.1 hconn
  refine ⟨hJ.isOpen_range.preimage continuous_subtype_val, ((isCompact_closedBall _ _).image
    hJ.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val,
    eq_univ_of_forall fun b => ?_, ?_, ?_, kU, hkU'⟩
  · by_cases h : (b : B) ∈ J '' closedBall 0 (r + 2)
    · exact Or.inl (image_subset_range _ _ h)
    · exact Or.inr h
  · convert isPathConnected_range jU.continuous
    exact Subset.antisymm (fun b hb => ⟨kU ⟨b, hb⟩, Subtype.ext (hkU' ⟨b, hb⟩)⟩)
      (range_subset_iff.2 fun z => ⟨z, rfl⟩)
  · convert isPathConnected_range jV.continuous
    exact Subset.antisymm (fun b hb => ⟨⟨b.1, hb⟩, rfl⟩) (range_subset_iff.2 fun b => b.2)

/-- A moved class pushed forward is the pushed class moved along the pushed path. -/
theorem mulEquivOfPath_map_cast {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : X} (d : Path a b) {y : Y} (hy : f b = y) (c : FundamentalGroup X a) :
    fundamentalGroupMulEquivOfPath ((d.map f.continuous).cast rfl hy.symm) (map f _ c) =
      mapOfEq f hy (fundamentalGroupMulEquivOfPath d c) := by
  subst hy
  rw [show mapOfEq f rfl (fundamentalGroupMulEquivOfPath d c) =
    map f _ (fundamentalGroupMulEquivOfPath d c) by simp [mapOfEq]]
  exact (map_fundamentalGroupMulEquivOfPath f d c).symm

/-- **A basis of the base less the centres**: all ends read counterclockwise in the chart. -/
theorem exists_basis_of_outer (hJ : IsOpenEmbedding J) (hconn : IsPathConnected (outerPart J r))
    (v : ↥(outerPart J r)) (ψB : FundamentalGroup ↥(outerPart J r) v ≃* FreeGroup (Gen ε g 0))
    (hrim : ∀ μ : C(Circle, ↥(outerPart J r)),
      (∀ z, (μ z : B) = J (((r : ℕ) + 5) * (z : ℂ))) →
        RepresentsLoop (ψB.symm (surfaceWord ε g 0)⁻¹) μ) :
    ∃ ψ : FundamentalGroup ↥(centresCompl J r)
        (centresMap hJ.continuous hJ.injective r (base (r + 1))) ≃* FreeGroup (Gen ε g r),
      (∀ i : Fin r, ψ (map (centresMap hJ.continuous hJ.injective r) _
        (lasso (r + 1) i.castSucc)) = FreeGroup.of (cone i)) ∧
      ψ (map (centresMap hJ.continuous hJ.injective r) _ (lasso (r + 1) (Fin.last r))) =
        surfaceWord ε g r * (baseWord ε g r)⁻¹ * (surfaceWord ε g r)⁻¹ ∧
      ∀ (p : Fin g × cond ε Bool Unit) (μ : C(Circle, ↥(outerPart J r))),
        RepresentsLoop (ψB.symm (FreeGroup.of (Sum.inr p))) μ →
          RepresentsLoop (ψ.symm (FreeGroup.of (Sum.inr p)))
            ((ContinuousMap.inclusion outerPart_subset_centresCompl).comp μ) := by
  let jU : C(complement (r + 1), ↥(centresCompl J r)) := centresMap hJ.continuous hJ.injective r
  let jV : C(↥(outerPart J r), ↥(centresCompl J r)) :=
    ContinuousMap.inclusion outerPart_subset_centresCompl
  let U : Set ↥(centresCompl J r) := {b | (b : B) ∈ range J}
  let V : Set ↥(centresCompl J r) := {b | (b : B) ∈ outerPart J r}
  obtain ⟨hU, hV, hUV, hUc, hVc, kU, hkU'⟩ :=
    exists_chart_part hJ hconn (U := U) (V := V) rfl rfl
  have hjU : ∀ z, jU z ∈ U := fun z => ⟨z, rfl⟩
  have hkU : jU.comp kU = ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext fun b =>
    Subtype.ext (hkU' b)
  let kV : C(↥V, ↥(outerPart J r)) := ⟨fun b => ⟨b.1.1, b.2⟩, by fun_prop⟩
  obtain ⟨j, hj, hjsurj, hWc⟩ := exists_overlap_circle hJ (U := U) (V := V) rfl rfl kU hkU'
  let rimU : C(Circle, complement (r + 1)) :=
    kU.comp ((ContinuousMap.inclusion inter_subset_left).comp j)
  let rimV : C(Circle, ↥(outerPart J r)) :=
    kV.comp ((ContinuousMap.inclusion inter_subset_right).comp j)
  have hrimU : ∀ z, (rimU z : ℂ) = ((r : ℕ) + 5) * (z : ℂ) := fun z => hJ.injective
    ((hkU' ⟨(j z).1, (j z).2.1⟩).trans (hj z))
  -- the bases of the two parts at the common base point
  obtain ⟨d, hd⟩ := exists_path_rim r rimU hrimU
  let l : Fin (r + 1) → FundamentalGroup (complement (r + 1)) (rimU 1) :=
    fun k => fundamentalGroupMulEquivOfPath d (lasso (r + 1) k)
  have hlprod : (List.ofFn l).prod = circleClass rimU := by
    rw [← hd, map_list_prod, List.map_ofFn]
    rfl
  have hl : Bijective (FreeGroup.lift l) := bijective_lift_transport d
  obtain ⟨q, hq⟩ := hrim rimV hj
  let ψV := (fundamentalGroupMulEquivOfPath q).symm.trans ψB
  have hψV : ψV (circleClass rimV) = (surfaceWord ε g 0)⁻¹ :=
    (congrArg ψV (show circleClass rimV = _ from hq.symm)).trans (by simp [ψV])
  set x₀ : ↥(centresCompl J r) := (j 1).1
  let ιA : FundamentalGroup (complement (r + 1)) (rimU 1) →*
      FundamentalGroup ↥(centresCompl J r) x₀ :=
    mapOfEq jU (DFunLike.congr_fun hkU ⟨x₀, (j 1).2.1⟩)
  let ιB : FundamentalGroup ↥(outerPart J r) (rimV 1) →*
      FundamentalGroup ↥(centresCompl J r) x₀ := map jV (rimV 1)
  obtain ⟨hkUsurj, hmU⟩ := exists_part_equiv jU kU hjU (DFunLike.congr_fun hkU)
    (fun z => Subtype.ext (hJ.injective (hkU' ⟨jU z, hjU z⟩))) ⟨x₀, (j 1).2.1⟩
  have hmV : ∀ a, ιB (map kV ⟨x₀, (j 1).2.2⟩ a) =
      map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, ↥(centresCompl J r)))
        ⟨x₀, (j 1).2.2⟩ a := fun a =>
    (map_comp_apply jV kV _ a).symm
  obtain ⟨hkVsurj, -⟩ := exists_part_equiv jV kV (fun b => b.2) (fun _ => rfl) (fun _ => rfl)
    ⟨x₀, (j 1).2.2⟩
  have hrims : ιA (circleClass rimU) = ιB (circleClass rimV) := by
    refine (mapOfEq_mk jU _ _).trans (congrArg (fun z => fromPath (Path.Homotopic.Quotient.mk z))
      (Path.ext (funext fun t => Subtype.ext ?_)))
    exact hkU' ⟨_, (j _).2.1⟩
  obtain ⟨fA, fB, Φ, hAB, hcone, hlast, hΦA, hΦB, hΦp, hgen⟩ :=
    exists_outer_amalgam l hl ψV hψV ιA ιB (hlprod.symm ▸ hrims)
  have hfg : ∀ c, fA.comp (map kU ⟨x₀, (j 1).2.1⟩)
        (map (ContinuousMap.inclusion inter_subset_left) (j 1) c) =
      fB.comp (map kV ⟨x₀, (j 1).2.2⟩)
        (map (ContinuousMap.inclusion inter_subset_right) (j 1) c) := by
    rw [hlprod] at hAB
    intro c
    obtain ⟨a, rfl⟩ := hjsurj c
    exact DFunLike.congr_fun (eq_of_circleClass
      (F := (fA.comp (map kU ⟨x₀, (j 1).2.1⟩)).comp
        ((map (ContinuousMap.inclusion inter_subset_left) (j 1)).comp (map j 1)))
      (F' := (fB.comp (map kV ⟨x₀, (j 1).2.2⟩)).comp
        ((map (ContinuousMap.inclusion inter_subset_right) (j 1)).comp (map j 1))) hAB) a
  obtain ⟨ψ₀, hsymm₀, hψU, -⟩ := exists_mulEquiv_of_isOpen_union hU hV hUV hUc hVc hWc
    (j 1).2 (fA.comp (map kU ⟨x₀, (j 1).2.1⟩)) (fB.comp (map kV ⟨x₀, (j 1).2.2⟩)) hfg Φ
    (fun a => (hΦA _).trans (hmU a)) (fun a => (hΦB _).trans (hmV a)) fun h h₁ h₂ => hgen h
      (fun a => by obtain ⟨c, rfl⟩ := hkUsurj a; exact h₁ c)
      fun a => by obtain ⟨c, rfl⟩ := hkVsurj a; exact h₂ c
  have hψA : ∀ a, ψ₀ (ιA a) = fA a := fun a => by
    obtain ⟨c, rfl⟩ := hkUsurj a
    exact (congrArg ψ₀ (hmU c)).trans (hψU c)
  have hx₀ : jU (rimU 1) = x₀ := DFunLike.congr_fun hkU ⟨x₀, (j 1).2.1⟩
  let d' : Path (jU (base (r + 1))) x₀ := (d.map jU.continuous).cast rfl hx₀.symm
  have hd' : ∀ k, fundamentalGroupMulEquivOfPath d' (map jU _ (lasso (r + 1) k)) = ιA (l k) :=
    fun k => mulEquivOfPath_map_cast jU d hx₀ _
  refine ⟨(fundamentalGroupMulEquivOfPath d').trans ψ₀, fun i => ?_, ?_, fun p μ hμ => ?_⟩
  · show ψ₀ (fundamentalGroupMulEquivOfPath d' (map jU _ (lasso (r + 1) i.castSucc))) = _
    rw [hd', hψA, hcone]
  · show ψ₀ (fundamentalGroupMulEquivOfPath d' (map jU _ (lasso (r + 1) (Fin.last r)))) = _
    rw [hd', hψA, hlast]
  · have h : RepresentsLoop (ψV.symm (FreeGroup.of (Sum.inr p))) μ := by
      show RepresentsLoop (fundamentalGroupMulEquivOfPath q (ψB.symm _)) μ
      rwa [representsLoop_mulEquivOfPath_iff]
    rw [← representsLoop_mulEquivOfPath_iff d', MulEquiv.symm_trans_apply,
      MulEquiv.apply_symm_apply, hsymm₀, hΦp]
    exact h.map jV

end NormalSurfaces.SeifertClass
