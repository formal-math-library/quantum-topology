import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Lemmas.Manifold.Slope
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SolidTorusCore

/-!
# The fundamental group of a Dehn filling

The group of a filling is a quotient of the group of the filled manifold in which the slope dies,
and a homomorphism that kills the slope extends to the filling.

## Main results

* `Canon.IsDehnFillingBy.surjective_map`
* `Canon.IsDehnFillingBy.nullhomotopic_slopeCurve`
* `Canon.IsDehnFillingBy.exists_perm_extending`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {M N K G : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace K] [Group G]

/-- Every class in the group of the circle is a power of the loop that runs once round. -/
theorem exists_zpow_circlePath (g : FundamentalGroup Circle 1) :
    ∃ n : ℤ, g = FundamentalGroup.fromPath ⟦circlePath⟧ ^ n := by
  let e := Circle.isAddQuotientCoveringMap_exp.toMultiplicative.fundamentalGroupEquiv
    (x := (1 : Circle)) ⟨0, Circle.exp_zero⟩
  have hc : ((MulOpposite.unop (e (FundamentalGroup.fromPath ⟦circlePath⟧))).toAdd : ℝ) =
      2 * Real.pi := by
    have h4 := Circle.isAddQuotientCoveringMap_exp.unop_fundamentalGroupToMulOpposite_smul
      (γ := FundamentalGroup.fromPath ⟦circlePath⟧) (e := ⟨0, Circle.exp_zero⟩)
    exact (add_zero _).symm.trans (h4.trans monodromy_circlePath)
  obtain ⟨n, hn⟩ := (MulOpposite.unop (e g)).toAdd.2
  refine ⟨n, e.injective ?_⟩
  rw [map_zpow]
  refine MulOpposite.unop_injective (Multiplicative.toAdd.injective (Subtype.ext ?_))
  rw [MulOpposite.unop_zpow, toAdd_zpow, AddSubgroup.coe_zsmul, hc]
  exact hn.symm

/-- A homomorphism that kills one based copy of a closed curve kills every loop through it. -/
theorem killsLoopsThrough_of_curve {x₀ : K} (ψ : FundamentalGroup K x₀ →* G) (γ : C(Circle, K))
    (c : Path x₀ (γ 1))
    (h : ψ (FundamentalGroup.fromPath
      (mk ((c.trans (circlePath.map γ.continuous)).trans c.symm))) = 1) :
    KillsLoopsThrough ψ γ := by
  let Φ : FundamentalGroup Circle 1 →* G := ψ.comp
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath c.symm).toMonoidHom.comp
      (FundamentalGroup.map γ 1))
  have hΦ : ∀ (l : Path (1 : Circle) 1), Φ (FundamentalGroup.fromPath (mk l)) =
      ψ (FundamentalGroup.fromPath (mk ((c.trans (l.map γ.continuous)).trans c.symm))) :=
    fun l => by
    refine congrArg ψ ?_
    show (mk c.symm).symm.trans ((mk (l.map γ.continuous)).trans (mk c.symm)) = _
    rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm, ← Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  have hall : ∀ g, Φ g = 1 := fun g => by
    obtain ⟨n, rfl⟩ := exists_zpow_circlePath g
    rw [map_zpow, show Φ (FundamentalGroup.fromPath ⟦circlePath⟧) = 1 from (hΦ _).trans h, one_zpow]
  intro y c' l
  obtain ⟨p⟩ : Joined (1 : Circle) y := PathConnectedSpace.joined _ _
  let u : Path x₀ x₀ := (c'.trans (p.map γ.continuous).symm).trans c.symm
  have key : FundamentalGroup.fromPath (mk ((c'.trans (l.map γ.continuous)).trans c'.symm)) =
      FundamentalGroup.fromPath (mk ((u.trans
        ((c.trans (((p.trans l).trans p.symm).map γ.continuous)).trans c.symm)).trans u.symm)) := by
    refine congrArg _ ?_
    have hcancel : ∀ {a b d : K} (r : Path.Homotopic.Quotient a b)
        (q : Path.Homotopic.Quotient b d), r.symm.trans (r.trans q) = q := fun r q => by
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    simp only [u, Path.map_trans, Path.trans_symm, Path.symm_symm, ← Path.map_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, hcancel]
  rw [key]
  have h1 := hall (FundamentalGroup.fromPath (mk ((p.trans l).trans p.symm)))
  rw [hΦ] at h1
  let U := FundamentalGroup.fromPath (mk u)
  rw [show FundamentalGroup.fromPath (mk ((u.trans
        ((c.trans (((p.trans l).trans p.symm).map γ.continuous)).trans c.symm)).trans u.symm)) =
      U⁻¹ * (FundamentalGroup.fromPath (mk ((c.trans (((p.trans l).trans p.symm).map
        γ.continuous)).trans c.symm)) * U) by
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rfl, map_mul, map_mul, h1, one_mul, ← map_mul, inv_mul_cancel, map_one]

/-- A freely null-homotopic curve gives the trivial class at every base point. -/
theorem killsLoopsThrough_of_nullhomotopic {Y : Type*} [TopologicalSpace Y] {x₀ : K}
    (ψ : FundamentalGroup K x₀ →* G) {F : C(Y, K)} (h : F.Nullhomotopic) :
    KillsLoopsThrough ψ F := by
  obtain ⟨a, ha⟩ := h
  refine KillsLoopsThrough.of_homotopic (fun y c l => ?_) ha
  rw [show (l.map (ContinuousMap.const Y a).continuous) = Path.refl a from
    Path.ext (funext fun _ => rfl)]
  have h' : ∀ c' : Path x₀ a, mk ((c'.trans (Path.refl a)).trans c'.symm) =
      Path.Homotopic.Quotient.refl x₀ := fun c' => by
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  exact (congrArg (fun g => ψ (FundamentalGroup.fromPath g)) (h' c)).trans (map_one ψ)

/-- A based conjugate of a loop maps to the based conjugate of its image. -/
theorem mapOfEq_conj {X : Type*} [TopologicalSpace X] (F : C(X, K)) {x₀ : X} {y₀ : K}
    (hF : F x₀ = y₀) {a : X} (c : Path x₀ a) (l : Path a a) :
    FundamentalGroup.mapOfEq F hF (FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm))) =
      FundamentalGroup.fromPath (mk ((((c.map F.continuous).cast hF.symm rfl).trans
        (l.map F.continuous)).trans ((c.map F.continuous).cast hF.symm rfl).symm)) := by
  subst hF
  simp only [FundamentalGroup.mapOfEq_apply]
  refine (Path.Homotopic.Quotient.cast_rfl_rfl _).trans ?_
  show FundamentalGroup.fromPath (mk (((c.trans l).trans c.symm).map F.continuous)) = _
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

/-- A map with a left inverse which is also a right inverse up to homotopy is onto on the
fundamental groups. -/
theorem surjective_map_of_homotopic_id {f : C(M, K)} {r : C(K, M)} {a₀ : M}
    (hra : r (f a₀) = a₀) (hom : (f.comp r).Homotopic (ContinuousMap.id K)) :
    Function.Surjective (FundamentalGroup.map f a₀) := by
  intro γ
  have hfr : (f.comp r) (f a₀) = f a₀ := congrArg f hra
  obtain ⟨p, hp⟩ := exists_mulEquiv_of_homotopic hom (x := f a₀) hfr rfl
  let F := FundamentalGroup.mapOfEq (f.comp r) hfr
  let u := FundamentalGroup.fromPath (mk p)
  have hF : ∀ x, u * F x * u⁻¹ = x := fun x => by
    refine (equivOfPath_loop p (F x)).symm.trans ((hp x).trans ?_)
    exact ((FundamentalGroup.mapOfEq_apply _ _ _).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)).trans (fundamentalGroup_map_id x)
  have hu : F u = u := by
    have := hF u
    rwa [mul_inv_eq_iff_eq_mul, mul_right_inj] at this
  refine ⟨FundamentalGroup.mapOfEq r hra (u * γ * u⁻¹), ?_⟩
  have hγ : F (u * γ * u⁻¹) = γ := by rw [map_mul, map_mul, map_inv, hu, hF]
  refine Eq.trans ?_ hγ
  show _ = FundamentalGroup.mapOfEq (f.comp r) hfr _
  rw [← mapOfEq_comp f r hra rfl hfr]
  exact ((FundamentalGroup.mapOfEq_apply _ _ _).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

namespace IsDehnFillingBy

open SolidTorus SolidTorusCore

variable {e : Torus → M} {s : Slope} {j : M → N} {h : Unit → SolidTorus → N}
  (hf : IsDehnFillingBy (fun _ : Unit => e) (fun _ => s) j h)

include hf in
theorem range_union : range j ∪ range (h ()) = univ := by
  rw [← hf.union_eq_univ]; congr 1; exact (iUnion_const (ι := Unit) _).symm

include hf in
/-- The open solid torus is open in the filling. -/
theorem isOpen_image_openPart : IsOpen (h () '' openPart) := by
  have : h () '' openPart = (range j)ᶜ := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩ hx
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ : h () p ∈ h () '' SolidTorus.boundary :=
        hf.inter_eq () ▸ ⟨hx, mem_range_self p⟩
      exact boundaryMap_notMem_openPart t ((hf.isClosedEmbedding_solidTorus ()).injective ht ▸ hp)
    · intro hx
      obtain ⟨p, rfl⟩ :=
        (hf.range_union.symm ▸ mem_univ x : x ∈ range j ∪ range (h ())).resolve_left hx
      refine ⟨p, ?_, rfl⟩
      by_contra hp
      have h1 : ‖(p.2 : ℂ)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.1 p.2.2) (not_lt.1 hp)
      have hb : h () p ∈ h () '' SolidTorus.boundary :=
        ⟨p, ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 h1⟩), rfl⟩, rfl⟩
      rw [← hf.inter_eq ()] at hb
      exact hx hb.1
  exact this ▸ hf.isClosedEmbedding.isClosed_range.isOpen_compl

include hf in
theorem mem_coreCompl (a : M) : j a ∈ coreCompl (h ()) := by
  rintro ⟨z, hz⟩
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ : h () (core z) ∈ h () '' SolidTorus.boundary :=
    hf.inter_eq () ▸ ⟨⟨a, hz.symm⟩, mem_range_self _⟩
  have := congrArg (fun q : SolidTorus => (q.2 : ℂ))
    ((hf.isClosedEmbedding_solidTorus ()).injective ht)
  exact Circle.coe_ne_zero t.2 this

/-- The copy of the filled manifold in the complement of the core. -/
def toCoreCompl : C(M, coreCompl (h ())) :=
  ⟨fun a => ⟨j a, hf.mem_coreCompl a⟩, hf.isClosedEmbedding.continuous.subtype_mk _⟩

/-- Maps on two closed pieces that agree where they meet glue. -/
private theorem exists_glued {A B U Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace U] [TopologicalSpace Z] {a : A → U} {b : B → U} (ha : IsClosedEmbedding a)
    (hb : IsClosedEmbedding b) (hcov : range a ∪ range b = univ) (f : C(A, Z)) (g : C(B, Z))
    (hfg : ∀ x y, a x = b y → f x = g y) :
    ∃ F : C(U, Z), (∀ x, F (a x) = f x) ∧ ∀ y, F (b y) = g y := by
  let S : C(A ⊕ B, U) := ⟨Sum.elim a b, ha.continuous.sumElim hb.continuous⟩
  have hsurj : Function.Surjective S := fun u => by
    rcases (hcov ▸ mem_univ u : u ∈ range a ∪ range b) with ⟨x, rfl⟩ | ⟨y, rfl⟩
    exacts [⟨.inl x, rfl⟩, ⟨.inr y, rfl⟩]
  have hq : IsQuotientMap S :=
    (ha.isClosedMap.sumElim hb.isClosedMap).isQuotientMap S.continuous hsurj
  let T : C(A ⊕ B, Z) := ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩
  have hfac : Function.FactorsThrough T S := by
    rintro (x | y) (x' | y') he
    · exact congrArg f (ha.injective he)
    · exact hfg x y' he
    · exact (hfg x' y he.symm).symm
    · exact congrArg g (hb.injective he)
  exact ⟨hq.lift T hfac, fun x => congrArg (fun F => F (Sum.inl x)) (hq.lift_comp T hfac),
    fun y => congrArg (fun F => F (Sum.inr y)) (hq.lift_comp T hfac)⟩

include hf in
/-- The complement of the core retracts to the filled manifold, and the meridian of the glued
solid torus goes to the curve of the gluing. -/
theorem exists_coreRetraction {φ : Torus ≃ₜ Torus} (hφ : ∀ t, j (e (φ t)) = h () (boundaryMap t)) :
    ∃ r : C(coreCompl (h ()), M), (∀ a, r (hf.toCoreCompl a) = a) ∧
      (∀ w, r (meridianCircle (hf.isClosedEmbedding_solidTorus ()) w) = e (φ (1, w))) ∧
      (hf.toCoreCompl.comp r).Homotopic (ContinuousMap.id _) := by
  have hh := hf.isClosedEmbedding_solidTorus ()
  let b : {p : SolidTorus // (p.2 : ℂ) ≠ 0} → coreCompl (h ()) := fun p =>
    ⟨h () p.1, (mem_coreCompl_iff hh _).2 p.2⟩
  have hcA : Continuous b := (hh.continuous.comp continuous_subtype_val).subtype_mk _
  have hb : IsClosedEmbedding b := by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap hcA
      (fun p q e => Subtype.ext (hh.injective (congrArg Subtype.val e))) fun C hC => ?_
    obtain ⟨D, hD, rfl⟩ := isClosed_induced_iff.1 hC
    refine isClosed_induced_iff.2 ⟨h () '' D, hh.isClosedMap D hD, ?_⟩
    ext x
    constructor
    · rintro ⟨p, hp, hpx⟩
      exact ⟨⟨p, (mem_coreCompl_iff hh _).1 (hpx ▸ x.2)⟩, hp, Subtype.ext hpx⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, hp, rfl⟩
  have ha : IsClosedEmbedding hf.toCoreCompl := by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap hf.toCoreCompl.continuous
      (fun p q e => hf.isClosedEmbedding.injective (congrArg Subtype.val e)) fun C hC => ?_
    refine isClosed_induced_iff.2 ⟨j '' C, hf.isClosedEmbedding.isClosedMap C hC, ?_⟩
    ext x
    constructor
    · rintro ⟨p, hp, hpx⟩
      exact ⟨p, hp, Subtype.ext hpx⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  have hcov : range hf.toCoreCompl ∪ range b = univ := eq_univ_of_forall fun x => by
    rcases (hf.range_union.symm ▸ mem_univ x.1 : x.1 ∈ range j ∪ range (h ())) with ⟨a, e⟩ | ⟨p, e⟩
    · exact .inl ⟨a, Subtype.ext e⟩
    · exact .inr ⟨⟨p, (mem_coreCompl_iff hh _).1 (e ▸ x.2)⟩, Subtype.ext e⟩
  let χ : C({p : SolidTorus // (p.2 : ℂ) ≠ 0}, Torus) := ⟨fun p =>
      (p.1.1, ⟨(p.1.2 : ℂ) / (‖(p.1.2 : ℂ)‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 p.2)])⟩), by
    refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk
      (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_) _)
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 p.2)⟩
  let eC : C(Torus, M) := ⟨e, (hf.isEmbedding ()).continuous⟩
  have hmeet : ∀ (a : M) (p : {p : SolidTorus // (p.2 : ℂ) ≠ 0}), hf.toCoreCompl a = b p →
      a = e (φ (χ p)) ∧ ‖(p.1.2 : ℂ)‖ = 1 := by
    intro a p hap
    have hap' : j a = h () p.1 := congrArg Subtype.val hap
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ : h () p.1 ∈ h () '' SolidTorus.boundary :=
      hf.inter_eq () ▸ ⟨⟨a, hap'⟩, mem_range_self _⟩
    have hp : p.1 = boundaryMap t := (hh.injective ht).symm
    have h1 : ‖(p.1.2 : ℂ)‖ = 1 := by rw [hp]; exact Circle.norm_coe t.2
    have hχ : χ p = t := by
      refine Prod.ext (congrArg Prod.fst hp :) (Subtype.ext ?_)
      show (p.1.2 : ℂ) / (‖(p.1.2 : ℂ)‖ : ℂ) = _
      rw [h1, Complex.ofReal_one, div_one, hp]
      rfl
    refine ⟨hf.isClosedEmbedding.injective ?_, h1⟩
    rw [hχ, hφ, hap', hp]
  obtain ⟨r, hra, hrb⟩ := exists_glued ha hb hcov (ContinuousMap.id M)
    (eC.comp ((φ : C(Torus, Torus)).comp χ)) fun a p hap => (hmeet a p hap).1
  refine ⟨r, hra, fun w => ?_, ?_⟩
  · have : meridianCircle hh w = b ⟨boundaryMap (1, w), Circle.coe_ne_zero w⟩ := rfl
    rw [this, hrb]
    show e (φ (χ _)) = _
    congr 2
    refine Prod.ext rfl (Subtype.ext ?_)
    show (w : ℂ) / (‖(w : ℂ)‖ : ℂ) = w
    rw [Circle.norm_coe, Complex.ofReal_one, div_one]
  -- the radial homotopy
  let sc : I × {p : SolidTorus // (p.2 : ℂ) ≠ 0} → ℝ := fun x =>
    x.1 + (1 - (x.1 : ℝ)) / ‖(x.2.1.2 : ℂ)‖
  have hsc : ∀ x, 0 < sc x ∧ ‖(sc x : ℂ) * (x.2.1.2 : ℂ)‖ ≤ 1 := fun x => by
    have hn : 0 < ‖(x.2.1.2 : ℂ)‖ := norm_pos_iff.2 x.2.2
    have h1 := mem_closedBall_zero_iff.1 x.2.1.2.2
    have hpos : 0 < sc x := by
      rcases x.1.2.1.lt_or_eq with ht | ht
      · have : 0 ≤ (1 - (x.1 : ℝ)) / ‖(x.2.1.2 : ℂ)‖ := div_nonneg (by linarith [x.1.2.2]) hn.le
        simp only [sc]; linarith
      · simp only [sc, ← ht]; simpa using hn
    refine ⟨hpos, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    simp only [sc]
    rw [add_mul, div_mul_cancel₀ _ hn.ne']
    nlinarith [x.1.2.2, x.1.2.1]
  let R : C(I × {p : SolidTorus // (p.2 : ℂ) ≠ 0}, coreCompl (h ())) := ⟨fun x =>
      b ⟨(x.2.1.1, ⟨_, mem_closedBall_zero_iff.2
      (hsc x).2⟩), mul_ne_zero (Complex.ofReal_ne_zero.2 (hsc x).1.ne') x.2.2⟩, by
    refine hcA.comp (Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
      (Continuous.subtype_mk ?_ _)) _)
    refine (Complex.continuous_ofReal.comp ((by fun_prop :
      Continuous fun x : I × {p : SolidTorus // (p.2 : ℂ) ≠ 0} => (x.1 : ℝ)).add
      (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_))).mul (by fun_prop)
    exact norm_ne_zero_iff.2 x.2.2⟩
  obtain ⟨H, hHa, hHb⟩ := exists_glued (IsClosedEmbedding.id.prodMap ha)
    (IsClosedEmbedding.id.prodMap hb) (a := Prod.map id hf.toCoreCompl)
    (b := Prod.map (id : I → I) b)
    (by
      refine eq_univ_of_forall fun x => ?_
      rcases (hcov.symm ▸ mem_univ x.2 : x.2 ∈ range hf.toCoreCompl ∪ range b) with ⟨a, e⟩ | ⟨p, e⟩
      · exact .inl ⟨(x.1, a), Prod.ext rfl e⟩
      · exact .inr ⟨(x.1, p), Prod.ext rfl e⟩)
    (hf.toCoreCompl.comp ContinuousMap.snd) R fun x y hxy => by
      have h1 := (hmeet x.2 y.2 (congrArg Prod.snd hxy)).2
      refine (congrArg Prod.snd hxy).trans
        (congrArg b (Subtype.ext (Prod.ext rfl (Subtype.ext ?_))))
      simp [sc, h1]
  refine ⟨⟨H, fun u => ?_, fun u => ?_⟩⟩ <;>
    rcases (hcov.symm ▸ mem_univ u : u ∈ range hf.toCoreCompl ∪ range b) with ⟨a, rfl⟩ | ⟨p, rfl⟩
  · refine (hHa (0, a)).trans ?_
    simp [hra]
  · refine (hHb (0, p)).trans ?_
    show b _ = hf.toCoreCompl (r (b p))
    rw [hrb]
    refine Subtype.ext ?_
    show h () _ = j (e (φ (χ p)))
    rw [hφ]
    refine congrArg (h ()) (Prod.ext rfl (Subtype.ext ?_))
    simp [sc, χ, boundaryMap, div_eq_inv_mul]
  · exact hHa (1, a)
  · refine (hHb (1, p)).trans (congrArg b (Subtype.ext (Prod.ext rfl (Subtype.ext ?_))))
    simp [sc]

variable [T2Space N] [LocallyPathConnectedSpace N] [PathConnectedSpace M]

include hf in
omit [T2Space N] [LocallyPathConnectedSpace N] in
theorem pathConnectedSpace_coreCompl : PathConnectedSpace (coreCompl (h ())) := by
  obtain ⟨φ, hφ⟩ := hf.exists_gluingMap ()
  obtain ⟨r, hra, -, ⟨H⟩⟩ := hf.exists_coreRetraction hφ
  have hM : IsPathConnected (range hf.toCoreCompl) :=
    isPathConnected_range hf.toCoreCompl.continuous
  refine { nonempty := ⟨hf.toCoreCompl PathConnectedSpace.nonempty.some⟩, joined := fun x y => ?_ }
  have h1 : ∀ u, Joined (hf.toCoreCompl (r u)) u := fun u => ⟨H.evalAt u⟩
  exact ((h1 x).symm.trans ⟨(PathConnectedSpace.somePath (r x) (r y)).map
    hf.toCoreCompl.continuous⟩).trans (h1 y)

include hf in
/-- The group of the filled manifold maps onto the group of the filling. -/
theorem surjective_map (a₀ : M) :
    Function.Surjective (FundamentalGroup.map
      (⟨j, hf.isClosedEmbedding.continuous⟩ : C(M, N)) a₀) := by
  have hh := hf.isClosedEmbedding_solidTorus ()
  have := hf.pathConnectedSpace_coreCompl
  obtain ⟨φ, hφ⟩ := hf.exists_gluingMap ()
  obtain ⟨r, hra, -, hom⟩ := hf.exists_coreRetraction hφ
  intro g
  obtain ⟨γ, rfl⟩ := surjective_map_coreCompl hh hf.isOpen_image_openPart (hf.toCoreCompl a₀) g
  obtain ⟨x, rfl⟩ := surjective_map_of_homotopic_id (hra a₀) hom γ
  exact ⟨x, fundamentalGroup_map_comp ⟨Subtype.val, continuous_subtype_val⟩ hf.toCoreCompl x⟩

include hf in
omit [T2Space N] [LocallyPathConnectedSpace N] [PathConnectedSpace M] in
/-- The curve of the slope is null-homotopic in the filling. -/
theorem nullhomotopic_slopeCurve {p q : ℤ} {hpq : IsCoprime p q}
    (hs : s = Slope.ofCoprime p q hpq) :
    (((⟨j, hf.isClosedEmbedding.continuous⟩ : C(M, N)).comp
      ⟨e, (hf.isEmbedding ()).continuous⟩).comp (torusCurve p q)).Nullhomotopic := by
  obtain ⟨φ, hφ⟩ := hf.exists_gluingMap ()
  obtain ⟨_, hs'⟩ := hf.isRepresentedBy_gluingMap () hφ
  obtain ⟨f, hfi, (hfC : f '' (φ '' meridian) = range (torusCurve p q))⟩ :=
    (Quotient.exact (hs'.trans hs) :
      AreAmbientIsotopic (φ '' meridian) (range (torusCurve p q)))
  let m : C(Circle, Torus) := ⟨fun w => (1, w), by fun_prop⟩
  let θ : C(Circle, Circle) := ⟨fun z => (φ.symm (f.symm (torusCurve p q z))).2, by fun_prop⟩
  have hθ : ∀ z, f (φ (m (θ z))) = torusCurve p q z := fun z => by
    obtain ⟨_, ⟨x, hx, rfl⟩, hxz⟩ : torusCurve p q z ∈ f '' (φ '' meridian) :=
      hfC ▸ mem_range_self z
    have : m (θ z) = x := by
      refine Prod.ext (Eq.symm hx) ?_
      show (φ.symm (f.symm (torusCurve p q z))).2 = x.2
      rw [← hxz, f.symm_apply_apply, φ.symm_apply_apply]
    rw [this, hxz]
  let je : C(Torus, N) := (⟨j, hf.isClosedEmbedding.continuous⟩ : C(M, N)).comp
    ⟨e, (hf.isEmbedding ()).continuous⟩
  have hom := (hfi.homotopic_comp je).comp
    (ContinuousMap.Homotopic.refl (((φ : C(Torus, Torus)).comp m).comp θ))
  have : ContractibleSpace ClosedDisc :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let d : C(Circle, ClosedDisc) := ⟨fun w => (boundaryMap (1, w)).2,
    continuous_snd.comp (continuous_boundaryMap.comp (by fun_prop))⟩
  let g : C(ClosedDisc, N) := ⟨fun x => h () (1, x),
    (hf.isClosedEmbedding_solidTorus ()).continuous.comp (by fun_prop)⟩
  obtain ⟨c, hc⟩ := (((id_nullhomotopic ClosedDisc).comp_right g).comp_left d).comp_left θ
  refine ⟨c, ?_⟩
  rw [show (je.comp (f : C(Torus, Torus))).comp (((φ : C(Torus, Torus)).comp m).comp θ) =
      je.comp (torusCurve p q) from ContinuousMap.ext fun z => congrArg je (hθ z),
    show (je.comp (Homeomorph.refl Torus : C(Torus, Torus))).comp
      (((φ : C(Torus, Torus)).comp m).comp θ) = (((g.comp (ContinuousMap.id _)).comp d).comp θ) from
      ContinuousMap.ext fun z => hφ (m (θ z))] at hom
  exact hom.symm.trans hc

include hf in
/-- A homomorphism that kills small loops and the slope extends to the filling. -/
theorem exists_perm_extending {p q : ℤ} {hpq : IsCoprime p q} (hs : s = Slope.ofCoprime p q hpq)
    (k : C(M, K)) (a₀ : M) (ψ : FundamentalGroup K (k a₀) →* G)
    (hsmall : ∀ x : K, ∃ V ∈ 𝓝 x, ∀ (a : K) (c : Path (k a₀) a) (l : Path a a),
      (∀ t, l t ∈ V) → ψ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) = 1)
    (hslope : KillsLoopsThrough ψ
      ((k.comp ⟨e, (hf.isEmbedding ()).continuous⟩).comp (torusCurve p q))) :
    ∃ Ψ : FundamentalGroup N (j a₀) →* Equiv.Perm G, ∀ γ,
      Ψ (FundamentalGroup.map ⟨j, hf.isClosedEmbedding.continuous⟩ a₀ γ) =
        Equiv.mulRight (ψ (FundamentalGroup.map k a₀ γ))⁻¹ := by
  have hh := hf.isClosedEmbedding_solidTorus ()
  have := hf.pathConnectedSpace_coreCompl
  obtain ⟨φ, hφ⟩ := hf.exists_gluingMap ()
  obtain ⟨r, hra, hrm, -⟩ := hf.exists_coreRetraction hφ
  let F : C(coreCompl (h ()), K) := k.comp r
  have hF : F (hf.toCoreCompl a₀) = k a₀ := congrArg k (hra a₀)
  let ψ' := ψ.comp (FundamentalGroup.mapOfEq F hF)
  have hψ' : ∀ {a : coreCompl (h ())} (c : Path (hf.toCoreCompl a₀) a) (l : Path a a),
      ψ' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) =
        ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((((c.map F.continuous).cast hF.symm rfl).trans
          (l.map F.continuous)).trans ((c.map F.continuous).cast hF.symm rfl).symm))) :=
    fun c l => congrArg ψ (mapOfEq_conj F hF c l)
  have hmer : KillsLoopsThrough ψ (F.comp (meridianCircle hh)) := by
    obtain ⟨_, hs'⟩ := hf.isRepresentedBy_gluingMap () hφ
    obtain ⟨f, hfi, (hfC : f '' (φ '' meridian) = range (torusCurve p q))⟩ :=
      (Quotient.exact (hs'.trans hs) :
        AreAmbientIsotopic (φ '' meridian) (range (torusCurve p q)))
    have hc : IsEmbedding (torusCurve p q) :=
      ((torusCurve p q).continuous.isClosedEmbedding (torusCurve_injective hpq)).isEmbedding
    have hin : ∀ w : Circle, f (φ (1, w)) ∈ range (torusCurve p q) := fun w =>
      hfC ▸ ⟨_, ⟨(1, w), rfl, rfl⟩, rfl⟩
    let θ : C(Circle, Circle) := ⟨fun w => hc.toHomeomorph.symm ⟨f (φ (1, w)), hin w⟩,
      hc.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
    have hθ : ∀ w, torusCurve p q (θ w) = f (φ (1, w)) := fun w =>
      congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply ⟨f (φ (1, w)), hin w⟩)
    let ke := k.comp ⟨e, (hf.isEmbedding ()).continuous⟩
    let m : C(Circle, Torus) := ⟨fun w => (1, w), by fun_prop⟩
    have hom := (hfi.homotopic_comp ke).comp
      (ContinuousMap.Homotopic.refl ((φ : C(Torus, Torus)).comp m))
    refine KillsLoopsThrough.of_homotopic (hslope.comp θ) ?_
    convert hom using 1
    · exact ContinuousMap.ext fun w => congrArg k (hrm w)
    · exact ContinuousMap.ext fun w => congrArg ke (hθ w)
  obtain ⟨Ψ, hΨ⟩ := exists_perm_extending_coreCompl hh hf.isOpen_image_openPart ψ'
    (fun x hx => by
      obtain ⟨V, hV, hloop⟩ := hsmall (F ⟨x, hx⟩)
      refine ⟨Subtype.val '' (F ⁻¹' V), (isOpen_coreCompl hh).isOpenMap_subtype_val.image_mem_nhds
        (F.continuous.continuousAt.preimage_mem_nhds hV), fun a c l hl => ?_⟩
      rw [hψ']
      refine hloop _ _ _ fun t => ?_
      obtain ⟨y, hy, hyt⟩ := hl t
      show F (l t) ∈ V
      rw [← Subtype.val_injective hyt]
      exact hy)
    (fun y c l => (hψ' c _).trans (hmer y _ l))
  refine ⟨Ψ, fun γ => ?_⟩
  refine ((congrArg Ψ (fundamentalGroup_map_comp ⟨Subtype.val, continuous_subtype_val⟩
    hf.toCoreCompl γ)).trans (hΨ _)).trans ?_
  congr 3
  show ψ (FundamentalGroup.mapOfEq F hF _) = _
  refine congrArg ψ ?_
  rw [FundamentalGroup.mapOfEq_apply]
  induction γ using Quotient.inductionOn with | _ q
  exact congrArg _ (Path.ext (funext fun t => congrArg k (hra (q t))))

include hf in
omit [T2Space N] [LocallyPathConnectedSpace N] in
/-- A filling of a path connected space is path connected. -/
theorem pathConnectedSpace : PathConnectedSpace N := by
  have : PathConnectedSpace ClosedDisc :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  obtain ⟨φ, hφ⟩ := hf.exists_gluingMap ()
  refine pathConnectedSpace_iff_univ.2 (hf.range_union ▸ ?_)
  exact (isPathConnected_range hf.isClosedEmbedding.continuous).union
    (isPathConnected_range (hf.isClosedEmbedding_solidTorus ()).continuous)
    ⟨_, ⟨_, hφ (1, 1)⟩, mem_range_self _⟩

end IsDehnFillingBy

end Canon

end
