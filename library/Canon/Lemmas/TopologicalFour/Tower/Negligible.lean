/-
Removing a tube whose meridian dies keeps the fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Negligible subsets

A closed tube over a connected base whose meridian is null-homotopic in the complement can be
removed without changing the fundamental group.  For a surface with a transverse sphere the
punctured sphere bounds the meridian, so this is the reason why a body of a capped grope with
transverse spheres is invisible to the fundamental group of its complement.

## Main results

* `TopologicalFour.bijective_map_of_isOpen_union`: the part of the theorem of Seifert and van
  Kampen that is used.
* `TopologicalFour.isPathConnected_of_isOpen_union`: one piece of an open cover of a
  path-connected space is path-connected when the intersection is.
* `TopologicalFour.bijective_map_compl_tube`: removing the closed tube.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace TopologicalFour

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]

/-- A map homotopic to a constant induces the trivial homomorphism of fundamental groups. -/
theorem map_eq_one_of_nullhomotopic (f : C(A, X)) (hf : f.Nullhomotopic) (a : A)
    (c : FundamentalGroup A a) : FundamentalGroup.map f a c = 1 := by
  obtain ⟨y, ⟨F⟩⟩ := hf
  induction c using Path.Homotopic.Quotient.ind with | _ p =>
  have key : ∀ {u v : X} (q : Path u u) (e : Path u v),
      (q.trans e).Homotopic (e.trans (Path.refl v)) → q.Homotopic (Path.refl u) := by
    intro u v q e h
    refine Path.Homotopic.Quotient.exact ?_
    have h' := congrArg (fun r => r.trans (Path.Homotopic.Quotient.mk e).symm)
      (Path.Homotopic.Quotient.eq.2 h)
    simpa [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] using h'
  have e : p.map (map_continuous (ContinuousMap.const A y)) = Path.refl y := by ext t; rfl
  have h := Path.Homotopic.map_trans_evalAt F p
  rw [e] at h
  exact Path.Homotopic.Quotient.eq.2 (key (v := y) (p.map (map_continuous f)) (F.evalAt a) h)

variable {U V : Set X}

/-- One of two open sets covering a path-connected space is path-connected when the intersection
is. -/
theorem isPathConnected_of_isOpen_union [PathConnectedSpace X] (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hW : IsPathConnected (U ∩ V)) : IsPathConnected U := by
  obtain ⟨w, hw, hWj⟩ := hW
  refine ⟨w, hw.1, fun {b} hb => ?_⟩
  let γ : Path w b := PathConnectedSpace.somePath w b
  let T : Set I := {t | γ t ∈ V ∨ JoinedIn U w (γ t)}
  have hcov : ∀ x, x ∈ U ∨ x ∈ V := fun x => (mem_union _ _ _).1 (hUV.ge (mem_univ x))
  have near : ∀ t, γ t ∈ U → ∃ ε > 0, ∀ s, dist s t < ε → JoinedIn U (γ t) (γ s) := by
    intro t ht
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (hU.preimage γ.continuous) t ht
    refine ⟨ε, hε, fun s hs => ⟨γ.subpath t s, fun r => ?_⟩⟩
    refine h (Metric.mem_ball.2 (lt_of_le_of_lt ?_ hs))
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    have hr0 : (0 : ℝ) ≤ r := r.2.1
    have hr1 : (r : ℝ) ≤ 1 := r.2.2
    have e : ((Icc.convexComb t s r : I) : ℝ) - t = (r : ℝ) * ((s : ℝ) - t) := by
      rw [Icc.coe_convexComb]
      ring
    rw [e, abs_mul, abs_of_nonneg hr0]
    exact mul_le_of_le_one_left (abs_nonneg _) hr1
  have hopen : IsOpen T := by
    refine Metric.isOpen_iff.2 fun t ht => ?_
    by_cases htV : γ t ∈ V
    · obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (hV.preimage γ.continuous) t htV
      exact ⟨ε, hε, fun s hs => Or.inl (h hs)⟩
    · have hj := ht.resolve_left htV
      obtain ⟨ε, hε, h⟩ := near t hj.target_mem
      exact ⟨ε, hε, fun s hs => Or.inr (hj.trans (h s (Metric.mem_ball.1 hs)))⟩
  have hclosed : IsClosed T := by
    refine isOpen_compl_iff.1 (Metric.isOpen_iff.2 fun t ht => ?_)
    have htU : γ t ∈ U := (hcov _).resolve_right fun h => ht (Or.inl h)
    obtain ⟨ε, hε, h⟩ := near t htU
    refine ⟨ε, hε, fun s hs hsT => ht (Or.inr ?_)⟩
    have hs' := h s (Metric.mem_ball.1 hs)
    refine (hsT.elim (fun hsV => ?_) id).trans hs'.symm
    exact (hWj ⟨hs'.target_mem, hsV⟩).mono inter_subset_left
  have hT : T = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, Or.inl (by rw [γ.source]; exact hw.2)⟩
  have h1 : (1 : I) ∈ T := hT ▸ mem_univ _
  change γ 1 ∈ V ∨ JoinedIn U w (γ 1) at h1
  rw [γ.target] at h1
  exact h1.elim (fun h => (hWj ⟨hb, h⟩).mono inter_subset_left) id

/-- When an open path-connected set `V` adds to the open set `U` no generator (the intersection
surjects onto its group) and no relation (what dies there dies in `U`), the inclusion of `U` is
an isomorphism on fundamental groups. -/
theorem bijective_map_of_isOpen_union (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hUc : IsPathConnected U) (hVc : IsPathConnected V) (hW : IsPathConnected (U ∩ V)) {x : X}
    (hxU : x ∈ U) (hxV : x ∈ V)
    (hsurj : Function.Surjective
      (FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))
        ⟨x, hxU, hxV⟩))
    (hker : ∀ c : FundamentalGroup ↥(U ∩ V) ⟨x, hxU, hxV⟩,
      FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)) _ c = 1 →
      FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U)) _ c = 1) :
    Function.Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) ⟨x, hxU⟩) := by
  let iU := FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U))
    ⟨x, hxU, hxV⟩
  let iV := FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))
    ⟨x, hxU, hxV⟩
  let jU := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) ⟨x, hxU⟩
  let jV := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) ⟨x, hxV⟩
  let g := MonoidHom.liftOfSurjective iV hsurj ⟨iU, fun c hc => hker c hc⟩
  have hg : ∀ c, g (iV c) = iU c := fun c =>
    MonoidHom.liftOfRightInverse_comp_apply iV (Function.surjInv hsurj)
      (Function.rightInverse_surjInv hsurj) ⟨iU, fun c hc => hker c hc⟩ c
  have hjj : ∀ c, jU (iU c) = jV (iV c) := by
    intro c
    induction c using Path.Homotopic.Quotient.ind with | _ p =>
    rfl
  obtain ⟨h, ⟨hhU, hhV⟩, -⟩ := FundamentalGroup.existsUnique_monoidHom_of_isOpen_union hU hV hUV
    hUc hVc hW hxU hxV (MonoidHom.id _) g fun c => (hg c).symm
  obtain ⟨k, -, huniq⟩ := FundamentalGroup.existsUnique_monoidHom_of_isOpen_union hU hV hUV
    hUc hVc hW hxU hxV jU jV hjj
  have hjg : jU.comp g = jV := by
    refine MonoidHom.ext fun d => ?_
    obtain ⟨c, rfl⟩ := hsurj d
    exact (congrArg jU (hg c)).trans (hjj c)
  have h1 : jU.comp h = k := huniq _
    ⟨by rw [MonoidHom.comp_assoc, hhU]; exact MonoidHom.comp_id _,
      by rw [MonoidHom.comp_assoc, hhV]; exact hjg⟩
  have h2 : MonoidHom.id _ = k := huniq _ ⟨MonoidHom.id_comp _, MonoidHom.id_comp _⟩
  refine ⟨fun a b hab => ?_, fun d => ⟨h d, DFunLike.congr_fun (h1.trans h2.symm) d⟩⟩
  have := congrArg h hab
  exact (DFunLike.congr_fun hhU a).symm.trans (this.trans (DFunLike.congr_fun hhU b))

/-- The plane without a closed disc is path-connected. -/
theorem isPathConnected_setOf_lt_norm (r : ℝ) :
    IsPathConnected {z : ℂ | r < ‖z‖} := by
  have e : {z : ℂ | r < ‖z‖} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioi r ×ˢ univ) := by
    ext z
    refine ⟨fun hz => ⟨(‖z‖, Complex.arg z), ⟨hz, mem_univ _⟩,
      Complex.norm_mul_exp_arg_mul_I z⟩, ?_⟩
    rintro ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩
    change r < ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_lt_of_le hρ (le_abs_self ρ)
  rw [e]
  have hc : Convex ℝ (Ioi r ×ˢ (univ : Set ℝ)) := (convex_Ioi r).prod convex_univ
  refine (hc.isPathConnected ?_).image (by fun_prop)
  exact ⟨(r + 1, 0), by simp⟩

/-- The plane outside a disc retracts to a circle: a map of it whose restriction to a circle
bounds a disc is null-homotopic. -/
theorem nullhomotopic_of_disc {r R : ℝ} (hr : 0 ≤ r) (hR : r < R)
    (f : C({z : ℂ | r < ‖z‖}, X)) (g : C(Metric.closedBall (0 : ℂ) 1, X))
    (hg : ∀ (z : Metric.closedBall (0 : ℂ) 1) (w : {z : ℂ | r < ‖z‖}),
      ‖(z : ℂ)‖ = 1 → (w : ℂ) = R * z → g z = f w) :
    f.Nullhomotopic := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hR0 : 0 < R := hr.trans_lt hR
  have hw : ∀ w : {z : ℂ | r < ‖z‖}, 0 < ‖(w : ℂ)‖ := fun w => hr.trans_lt w.2
  have hu : ∀ w : {z : ℂ | r < ‖z‖},
      ((‖(w : ℂ)‖⁻¹ : ℝ) : ℂ) * w ∈ Metric.closedBall (0 : ℂ) 1 := fun w => by
    simp [inv_mul_cancel₀ (hw w).ne']
  let u : C({z : ℂ | r < ‖z‖}, Metric.closedBall (0 : ℂ) 1) :=
    ⟨fun w => ⟨_, hu w⟩,
      Continuous.subtype_mk ((Complex.continuous_ofReal.comp
        ((continuous_subtype_val.norm).inv₀ fun w => (hw w).ne')).mul continuous_subtype_val) hu⟩
  obtain ⟨y, hy⟩ := (id_nullhomotopic (Metric.closedBall (0 : ℂ) 1))
  have hgu : (g.comp u).Nullhomotopic :=
    ⟨g y, by
      have := (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl g)
        (hy.comp (ContinuousMap.Homotopic.refl u)))
      simpa using this⟩
  obtain ⟨y', hy'⟩ := hgu
  refine ⟨y', ContinuousMap.Homotopic.trans ⟨?_⟩ hy'⟩
  have hc0 : ∀ p : I × {z : ℂ | r < ‖z‖},
      r < ‖((((1 - (p.1 : ℝ)) * ‖(p.2 : ℂ)‖ + (p.1 : ℝ) * R) * ‖(p.2 : ℂ)‖⁻¹ : ℝ) : ℂ) *
        (p.2 : ℂ)‖ := fun p => by
    have h1 : 0 ≤ (1 - (p.1 : ℝ)) := by linarith [p.1.2.2]
    have h2 : (0 : ℝ) ≤ p.1 := p.1.2.1
    have h3 : r < (1 - (p.1 : ℝ)) * ‖(p.2 : ℂ)‖ + (p.1 : ℝ) * R := by
      rcases h2.eq_or_lt with h | h
      · rw [← h]; simpa using (show r < ‖(p.2 : ℂ)‖ from p.2.2)
      · nlinarith [mul_nonneg h1 (sub_nonneg.2 (show r < ‖(p.2 : ℂ)‖ from p.2.2).le),
          mul_pos h (sub_pos.2 hR)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm, mul_assoc,
      inv_mul_cancel₀ (hw p.2).ne', mul_one, abs_of_pos (hr.trans_lt h3)]
    exact h3
  let c : I × {z : ℂ | r < ‖z‖} → {z : ℂ | r < ‖z‖} := fun p => ⟨_, hc0 p⟩
  have hc : Continuous c := by
    refine Continuous.subtype_mk ((Complex.continuous_ofReal.comp
      (Continuous.mul ?_ ?_)).mul (continuous_subtype_val.comp continuous_snd)) hc0
    · fun_prop
    · exact (continuous_subtype_val.comp continuous_snd).norm.inv₀ fun p => (hw p.2).ne'
  exact
    { toFun := fun p => f (c p)
      continuous_toFun := f.continuous.comp hc
      map_zero_left := fun w => congrArg f (Subtype.ext (by
        simp [c, mul_inv_cancel₀ (hw w).ne']))
      map_one_left := fun w => (hg (u w) (c (1, w)) (by
        simp [u, inv_mul_cancel₀ (hw w).ne']) (by
        simp [c, u]; ring)).symm }

/-- **A tube whose meridian dies is negligible.**  Let `Φ` be an open embedding of `S × ℂ` in a
path-connected space, with `S` path-connected and the tube of radius `r` closed.  If the meridian
of radius `R > r` over one point bounds a disc in the complement of this tube, removing the tube
does not change the fundamental group. -/
theorem bijective_map_compl_tube {S : Type*} [TopologicalSpace S] [PathConnectedSpace S]
    [PathConnectedSpace X] (Φ : C(S × ℂ, X)) (hΦ : IsOpenEmbedding Φ) {r R : ℝ} (hr : 0 ≤ r)
    (hR : r < R) (hK : IsClosed (Φ '' univ ×ˢ Metric.closedBall 0 r)) (s : S)
    (g : C(Metric.closedBall (0 : ℂ) 1, ↥(Φ '' univ ×ˢ Metric.closedBall 0 r)ᶜ))
    (hg : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (g z : X) = Φ (s, R * z))
    (x : ↥(Φ '' univ ×ˢ Metric.closedBall 0 r)ᶜ) :
    Function.Bijective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(Φ '' univ ×ˢ Metric.closedBall 0 r)ᶜ, X)) x) := by
  let U : Set X := (Φ '' univ ×ˢ Metric.closedBall 0 r)ᶜ
  let V : Set X := range Φ
  have hUV : U ∪ V = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ V
    · exact Or.inr hy
    · exact Or.inl fun ⟨p, _, hp⟩ => hy ⟨p, hp⟩
  have hmem : ∀ p : S × ℂ, Φ p ∈ U ↔ r < ‖p.2‖ := fun p => by
    simp [U, hΦ.injective.mem_set_image]
  have hz0 : r < ‖(R : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hR.trans_le (le_abs_self R)
  let z0 : {z : ℂ | r < ‖z‖} := ⟨R, hz0⟩
  let e : C(S × {z : ℂ | r < ‖z‖}, ↥(U ∩ V)) :=
    ⟨fun p => ⟨Φ (p.1, p.2), (hmem _).2 p.2.2, mem_range_self _⟩, by fun_prop⟩
  have hW : IsPathConnected (U ∩ V) := by
    have h := (isPathConnected_univ (X := S)).prod (isPathConnected_setOf_lt_norm r)
    convert h.image Φ.continuous using 1
    ext y
    constructor
    · rintro ⟨hy, p, rfl⟩
      exact ⟨p, ⟨trivial, (hmem p).1 hy⟩, rfl⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨(hmem p).2 hp, mem_range_self p⟩
  have hU : IsPathConnected U :=
    isPathConnected_of_isOpen_union hK.isOpen_compl hΦ.isOpen_range hUV hW
  have hV : IsPathConnected V := isPathConnected_range Φ.continuous
  -- it is enough to treat one base point
  suffices h : Function.Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) ⟨Φ (s, R), (hmem _).2 hz0⟩) by
    have : PathConnectedSpace ↥U := isPathConnected_iff_pathConnectedSpace.1 hU
    let q := PathConnectedSpace.somePath (⟨Φ (s, R), (hmem _).2 hz0⟩ : ↥U) x
    let Q := q.map continuous_subtype_val
    have hq : ∀ c, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) x
        (FundamentalGroup.fundamentalGroupMulEquivOfPath q c) =
        FundamentalGroup.fundamentalGroupMulEquivOfPath Q (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) _ c) := fun c =>
      FundamentalGroup.map_fundamentalGroupMulEquivOfPath _ q c
    refine (Function.Bijective.of_comp_iff _
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q).bijective).1 ?_
    rw [Function.comp_def, funext hq]
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath Q).bijective.comp h
  -- coordinates on `V` and on `U ∩ V`
  let eV : S × ℂ ≃ₜ ↥V := hΦ.toHomeomorph
  have heV : ∀ y : ↥V, Φ (eV.symm y) = y := fun y => congrArg Subtype.val (eV.apply_symm_apply y)
  let eW : S × {z : ℂ | r < ‖z‖} ≃ₜ ↥(U ∩ V) :=
    { toFun := e
      invFun := fun y => ((eV.symm ⟨y, y.2.2⟩).1, ⟨(eV.symm ⟨y, y.2.2⟩).2, by
        change r < ‖(eV.symm ⟨y, y.2.2⟩).2‖
        rw [← hmem, heV]
        exact y.2.1⟩)
      left_inv := fun p => by
        have : eV.symm ⟨Φ (p.1, p.2), mem_range_self _⟩ = (p.1, (p.2 : ℂ)) :=
          eV.symm_apply_apply (p.1, (p.2 : ℂ))
        exact Prod.ext (congrArg Prod.fst this :) (Subtype.ext (congrArg Prod.snd this :))
      right_inv := fun y => Subtype.ext (heV ⟨y, y.2.2⟩)
      continuous_toFun := e.continuous
      continuous_invFun := by fun_prop }
  have hW' := FundamentalGroup.map_homeomorph_bijective eW (s, z0)
  have hV' := FundamentalGroup.map_homeomorph_bijective eV (s, (R : ℂ))
  let eVc : C(S × ℂ, ↥V) := (eV : C(S × ℂ, ↥V))
  let eWc : C(S × {z : ℂ | r < ‖z‖}, ↥(U ∩ V)) := (eW : C(S × {z : ℂ | r < ‖z‖}, ↥(U ∩ V)))
  let j : C(S × {z : ℂ | r < ‖z‖}, S × ℂ) := ⟨fun p => (p.1, p.2), by fun_prop⟩
  have hj : ∀ γ, FundamentalGroup.map (ContinuousMap.inclusion
      (inter_subset_right : U ∩ V ⊆ V)) (e (s, z0)) (FundamentalGroup.map eWc (s, z0) γ) =
        FundamentalGroup.map eVc (s, (R : ℂ)) (FundamentalGroup.map j (s, z0) γ) := by
    intro γ
    induction γ using Path.Homotopic.Quotient.ind with | _ p =>
    rfl
  refine bijective_map_of_isOpen_union hK.isOpen_compl hΦ.isOpen_range hUV hU hV hW
    ((hmem _).2 hz0) (mem_range_self _) ?_ ?_
  · intro d
    obtain ⟨δ, rfl⟩ := hV'.2 d
    refine ⟨FundamentalGroup.map eWc (s, z0) (FundamentalGroup.map
      (FundamentalGroup.sliceLeft z0) s (FundamentalGroup.map ContinuousMap.fst (s, (R : ℂ)) δ)),
      (hj _).trans (congrArg _ ?_)⟩
    refine (FundamentalGroup.prodMulEquiv s (R : ℂ)).injective (Prod.ext ?_ (Subsingleton.elim _ _))
    induction δ using Path.Homotopic.Quotient.ind with | _ p =>
    rfl
  · intro c hc
    obtain ⟨γ, rfl⟩ := hW'.2 c
    have hc' : FundamentalGroup.map j (s, z0) γ = 1 :=
      hV'.1 ((hj γ).symm.trans (hc.trans (map_one _).symm))
    have hfst : FundamentalGroup.map ContinuousMap.fst (s, z0) γ = 1 := by
      have h := congrArg (FundamentalGroup.map ContinuousMap.fst (s, (R : ℂ))) hc'
      rw [map_one] at h
      refine Eq.trans ?_ h
      induction γ using Path.Homotopic.Quotient.ind with | _ p =>
      rfl
    have hγ : γ = FundamentalGroup.map (FundamentalGroup.sliceRight s) z0
        (FundamentalGroup.prodMulEquiv s z0 γ).2 :=
      (FundamentalGroup.prodMulEquiv s z0).injective
        ((Prod.ext (x := FundamentalGroup.prodMulEquiv s z0 γ)
          (y := (1, (FundamentalGroup.prodMulEquiv s z0 γ).2)) hfst rfl).trans
          (FundamentalGroup.prodMulEquiv_map_inr s z0 _).symm)
    rw [hγ]
    generalize (FundamentalGroup.prodMulEquiv s z0 γ).2 = β
    let f : C({z : ℂ | r < ‖z‖}, ↥U) :=
      ⟨fun w => ⟨Φ (s, (w : ℂ)), (hmem _).2 w.2⟩, by fun_prop⟩
    refine Eq.trans ?_ (map_eq_one_of_nullhomotopic f
      (nullhomotopic_of_disc hr hR f g fun z w hz hw => Subtype.ext ?_) z0 β)
    · induction β using Path.Homotopic.Quotient.ind with | _ p =>
      rfl
    · rw [hg z hz]
      exact congrArg (fun v => Φ (s, v)) hw.symm

end TopologicalFour
