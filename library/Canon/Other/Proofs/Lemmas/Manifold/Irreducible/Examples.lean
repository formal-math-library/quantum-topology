import Canon.Other.Proofs.Lemmas.Manifold.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.KleinBottle.TimesCircle
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective
import Mathlib.Topology.Homotopy.Lifting

/-!
# Further irreducible manifolds covered by three-space

The product of a torus and a line and the product of a Klein bottle and a circle are irreducible.
The folded torus in the latter is two-sided and injective on fundamental groups.
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- A subset that lifts to a covering space which retracts onto it is π₁-injective. -/
theorem IsPi1Injective.of_covering_retraction {M E : Type*} [TopologicalSpace M]
    [TopologicalSpace E] {S : Set M} {p : E → M} (cov : IsCoveringMap p) (σ : C(S, E))
    (hσ : ∀ x, p (σ x) = x) (r : C(E, S)) (hr : ∀ x, r (σ x) = x) : IsPi1Injective S := by
  intro x q q' h
  induction q using Path.Homotopic.Quotient.ind with
  | mk γ =>
  induction q' using Path.Homotopic.Quotient.ind with
  | mk δ =>
  have h' : (γ.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val) :=
    Path.Homotopic.Quotient.eq.1 h
  have hcomp : ∀ η : Path x x, (⟨p, cov.continuous⟩ : C(E, M)).comp
      (σ.comp η.toContinuousMap) = (η.map continuous_subtype_val).toContinuousMap :=
    fun η => ContinuousMap.ext fun t => hσ (η t)
  obtain ⟨H⟩ := (cov.homotopicRel_iff_comp (f₀ := σ.comp γ.toContinuousMap)
    (f₁ := σ.comp δ.toContinuousMap) (S := {0, 1}) ⟨0, Or.inl rfl, by simp⟩).2
    (by rw [hcomp, hcomp]; exact h')
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun q => r (H q)
    continuous_toFun := r.continuous.comp (map_continuous H)
    map_zero_left := fun t => (congr_arg r (H.apply_zero t)).trans (hr _)
    map_one_left := fun t => (congr_arg r (H.apply_one t)).trans (hr _)
    prop' := fun s t ht => (congr_arg r (H.prop' s t ht)).trans (hr _) }⟩

/-- The covering of the product of a torus and a line by three-space. -/
def torusLineProj (x : EuclideanSpace ℝ (Fin 3)) : (Circle × Circle) × ℝ :=
  ((Circle.exp (x 0), Circle.exp (x 1)), x 2)

theorem torusLineProj_add_sub {x y : EuclideanSpace ℝ (Fin 3)}
    (h : torusLineProj x = torusLineProj y) (z : EuclideanSpace ℝ (Fin 3)) :
    torusLineProj (z + (y - x)) = torusLineProj z := by
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := And.imp_left Prod.ext_iff.1 (Prod.ext_iff.1 h)
  simp only [torusLineProj, PiLp.add_apply, PiLp.sub_apply]
  exact Prod.ext (Prod.ext (exp_add_sub h₀ _) (exp_add_sub h₁ _))
    (by rw [show y 2 = x 2 from h₂.symm, sub_self, add_zero])

theorem isLocalHomeomorph_torusLineProj : IsLocalHomeomorph torusLineProj := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ (ℝ × ℝ) × ℝ :=
    { toFun := fun x => ((x 0, x 1), x 2)
      invFun := fun q => WithLp.toLp 2 ![q.1.1, q.1.2, q.2]
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hexp := Circle.isCoveringMap_exp.isLocalHomeomorph
  exact (isLocalHomeomorph_prodMap (isLocalHomeomorph_prodMap hexp hexp)
    (Homeomorph.refl ℝ).isLocalHomeomorph).comp e.isLocalHomeomorph

theorem surjective_torusLineProj : Function.Surjective torusLineProj := fun y => by
  obtain ⟨⟨a, b⟩, c⟩ := y
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a
  obtain ⟨t, rfl⟩ := Circle.exp_surjective b
  exact ⟨WithLp.toLp 2 ![s, t, c], by simp [torusLineProj]⟩

/-- The product of a torus and a line is irreducible. -/
theorem isIrreducible_torusLine : IsIrreducible ((Circle × Circle) × ℝ) := by
  refine isIrreducible_of_euclidean_cover isLocalHomeomorph_torusLineProj surjective_torusLineProj
    ?_ fun x y hxy hne => ⟨Homeomorph.addRight (y - x), torusLineProj_add_sub hxy, by simp,
      fun _ hK hK' => not_mapsTo_addRight (sub_ne_zero.2 (Ne.symm hne)) hK hK'⟩
  intro A _ _ _ f
  obtain ⟨a⟩ : Nonempty A := PathConnectedSpace.nonempty
  have key : ∀ h : C(A, Circle), ∃ H : C(A, ℝ), Circle.exp ∘ H = h := fun h => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective (h a)
    exact (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts h a t ht).exists.imp
      fun _ hH => hH.2
  obtain ⟨H₀, h₀⟩ := key ⟨fun b => (f b).1.1, by fun_prop⟩
  obtain ⟨H₁, h₁⟩ := key ⟨fun b => (f b).1.2, by fun_prop⟩
  exact ⟨⟨fun b => WithLp.toLp 2 ![H₀ b, H₁ b, (f b).2], by fun_prop⟩, funext fun b =>
    Prod.ext (Prod.ext (congrFun h₀ b) (congrFun h₁ b)) rfl⟩

/-- The product of a torus and a line is orientable. -/
theorem isOrientableManifold_torusLine : IsOrientableManifold 3 ((Circle × Circle) × ℝ) :=
  isOrientableManifold_of_translation_cover isLocalHomeomorph_torusLineProj
    surjective_torusLineProj fun _ _ h => torusLineProj_add_sub h

namespace KleinBottleTimesCircle

/-- The deck transformation `(x₀, x₁, x₂) ↦ (x₀, -x₁, x₂) + w`. -/
def glide (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun z := WithLp.toLp 2 ![z 0 + w 0, -z 1 + w 1, z 2 + w 2]
  invFun z := WithLp.toLp 2 ![z 0 - w 0, -(z 1 - w 1), z 2 - w 2]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem quot_eq_iff' {y z : EuclideanSpace ℝ (Fin 3)} :
    FlatTorus.quot y = FlatTorus.quot z ↔
      ∀ i, ((y i : ℝ) : UnitAddCircle) = ((z i : ℝ) : UnitAddCircle) :=
  ⟨fun h i => congrFun h i, fun h => funext h⟩

/-- The product of a Klein bottle and a circle is irreducible. -/
theorem isIrreducible : IsIrreducible Space := by
  refine isIrreducible_of_euclidean_cover isLocalHomeomorph_proj surjective_proj ?_ ?_
  · intro A _ _ _ f
    obtain ⟨a⟩ : Nonempty A := PathConnectedSpace.nonempty
    obtain ⟨q, hq⟩ := Quotient.mk_surjective (f a)
    obtain ⟨G, -, hG⟩ :=
      (isCoveringMap_fold.existsUnique_continuousMap_lifts f a q hq).exists
    have key : ∀ h : C(A, UnitAddCircle),
        ∃ H : C(A, ℝ), ∀ b, ((H b : ℝ) : UnitAddCircle) = h b := fun h => by
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (h a)
      obtain ⟨H, -, hH⟩ :=
        ((AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts h a t ht).exists
      exact ⟨H, congrFun hH⟩
    have hi : ∀ i : Fin 3, Continuous fun b => (G b : Fin 3 → UnitAddCircle) i := fun i =>
      (continuous_apply i).comp G.continuous
    choose H hH using fun i : Fin 3 => key ⟨_, hi i⟩
    refine ⟨⟨fun b => WithLp.toLp 2 fun i => H i b, by fun_prop⟩, funext fun b => ?_⟩
    refine Eq.trans ?_ (congrFun hG b)
    exact congrArg fold (funext fun i => hH i b)
  · intro x y hxy hne
    rcases fold_eq_iff.1 (show fold (FlatTorus.quot y) = fold (FlatTorus.quot x) from hxy.symm) with
      h | h
    · refine ⟨Homeomorph.addRight (y - x), fun z => congrArg fold ?_, by simp,
        fun _ hK hK' => not_mapsTo_addRight (sub_ne_zero.2 (Ne.symm hne)) hK hK'⟩
      exact quot_eq_iff'.2 fun i => by simp [quot_eq_iff'.1 h i]
    · have hflip : ∀ i : Fin 3, ((y i : ℝ) : UnitAddCircle) = flip (FlatTorus.quot x) i :=
        fun i => congrFun h i
      have h0 := hflip 0
      have h1 := hflip 1
      have h2 := hflip 2
      simp [flip, FlatTorus.quot] at h0 h1 h2
      refine ⟨glide (WithLp.toLp 2 ![y 0 - x 0, y 1 + x 1, y 2 - x 2]), fun z => ?_, ?_,
        fun _ hK hK' => not_mapsTo_of_shift (EuclideanSpace.proj (0 : Fin 3))
          (c := y 0 - x 0) ?_ (fun z => by simp [glide]) hK hK'⟩
      · refine fold_eq_iff.2 (Or.inr (funext fun i => ?_))
        fin_cases i <;> simp [glide, flip, FlatTorus.quot, h0, h1, h2]
      · ext i
        fin_cases i <;> simp [glide]
      · intro h'
        rw [sub_eq_zero] at h'
        rw [h', left_eq_add] at h0
        obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
        have : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by simp at hk; push_cast; linarith
        have := Int.cast_injective (α := ℝ) this
        omega

/-- The folded torus in the product of a Klein bottle and a circle. -/
def foldedTorus : Set Space := fold '' {p | p 0 = 0}

theorem flip_zero (p : Cover) : flip p 0 = p 0 + ((1 / 2 : ℝ) : UnitAddCircle) := rfl

theorem quarter_ne {s t : ℝ} (hs : |s| < 1) (ht : |t| < 1) :
    ((s / 4 : ℝ) : UnitAddCircle) ≠
      ((t / 4 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [← QuotientAddGroup.mk_add, ne_eq, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
    AddCircle.coe_eq_zero_iff]
  rintro ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  rw [abs_lt] at hs ht
  have h₁ : (k : ℝ) < 0 := by linarith [hs.2, ht.1]
  have h₂ : (-1 : ℝ) < k := by linarith [hs.1, ht.2]
  have : k < 0 := by exact_mod_cast h₁
  have : -1 < k := by exact_mod_cast h₂
  omega

theorem injOn_fold : InjOn fold {p | p 0 = 0} := by
  intro p hp q hq h
  refine (fold_eq_iff.1 h).resolve_right fun h' => ?_
  have := congrFun h' 0
  rw [flip_zero, show p 0 = 0 from hp, show q 0 = 0 from hq] at this
  exact quarter_ne (s := 0) (t := 0) (by simp) (by simp) (by simpa using this)

/-- The folded torus is a torus. -/
def foldedTorusHomeomorph : UnitAddCircle × UnitAddCircle ≃ₜ foldedTorus :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun q => ⟨fold ![0, q.1, q.2], ![0, q.1, q.2], rfl, rfl⟩)
      ⟨fun q q' h => by
        have h' := injOn_fold (show (![0, q.1, q.2] : Cover) 0 = 0 from rfl)
          (show (![0, q'.1, q'.2] : Cover) 0 = 0 from rfl) (congrArg Subtype.val h)
        exact Prod.ext (congrFun h' 1) (congrFun h' 2),
      fun y => by
        obtain ⟨p, hp, hy⟩ := y.2
        refine ⟨(p 1, p 2), Subtype.ext (hy ▸ congrArg fold (funext fun i => ?_))⟩
        fin_cases i
        · exact (show p 0 = 0 from hp).symm
        · rfl
        · rfl⟩)
    ((isCoveringMap_fold.continuous.comp (by
      show Continuous fun q : UnitAddCircle × UnitAddCircle =>
        (![0, q.1, q.2] : Fin 3 → UnitAddCircle)
      fun_prop)).subtype_mk _)

@[simp] theorem foldedTorusHomeomorph_apply (q : UnitAddCircle × UnitAddCircle) :
    (foldedTorusHomeomorph q : Space) = fold ![0, q.1, q.2] := rfl

theorem isPi1Injective_foldedTorus : IsPi1Injective foldedTorus := by
  let σ : C(foldedTorus, Cover) := ⟨fun x =>
      ![0, (foldedTorusHomeomorph.symm x).1, (foldedTorusHomeomorph.symm x).2], by
    show Continuous fun x => (![0, (foldedTorusHomeomorph.symm x).1,
      (foldedTorusHomeomorph.symm x).2] : Fin 3 → UnitAddCircle)
    fun_prop⟩
  refine IsPi1Injective.of_covering_retraction isCoveringMap_fold σ (fun x => ?_)
    ⟨fun p => foldedTorusHomeomorph (p 1, p 2), foldedTorusHomeomorph.continuous.comp
      ((continuous_apply 1).prodMk (continuous_apply 2))⟩ fun x => ?_
  · exact (foldedTorusHomeomorph_apply _).symm.trans
      (congrArg Subtype.val (foldedTorusHomeomorph.apply_symm_apply x))
  · exact foldedTorusHomeomorph.apply_symm_apply x

theorem isTwoSided_foldedTorus : IsTwoSided foldedTorus := by
  let d : (UnitAddCircle × UnitAddCircle) × Ioo (-1 : ℝ) 1 → Cover := fun r =>
    ![((r.2.1 / 4 : ℝ) : UnitAddCircle), r.1.1, r.1.2]
  have hd : IsLocalHomeomorph d := by
    let e : (UnitAddCircle × UnitAddCircle) × UnitAddCircle ≃ₜ Cover :=
      { toFun := fun q => ![q.2, q.1.1, q.1.2]
        invFun := fun v => ((v 1, v 2), v 0)
        left_inv := fun q => rfl
        right_inv := fun v => funext fun i => by fin_cases i <;> rfl
        continuous_toFun := by
          show Continuous fun q : (UnitAddCircle × UnitAddCircle) × UnitAddCircle =>
            (![q.2, q.1.1, q.1.2] : Fin 3 → UnitAddCircle)
          fun_prop
        continuous_invFun := ((continuous_apply 1).prodMk (continuous_apply 2)).prodMk
          (continuous_apply 0) }
    exact e.isLocalHomeomorph.comp (isLocalHomeomorph_prodMap (Homeomorph.refl _).isLocalHomeomorph
      (((AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph.comp
        (Homeomorph.mulRight₀ (4 : ℝ)⁻¹ (by norm_num)).isLocalHomeomorph).comp
        isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph))
  refine ⟨fun r => fold (d ((foldedTorusHomeomorph.symm r.1), r.2)), ?_, fun x => ?_⟩
  · refine ((isCoveringMap_fold.isLocalHomeomorph.comp hd).isOpenEmbedding_of_injective ?_).comp
      (foldedTorusHomeomorph.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding
    intro r r' h
    rcases fold_eq_iff.1 h with h' | h'
    · refine Prod.ext (Prod.ext (congrFun h' 1) (congrFun h' 2)) (Subtype.ext ?_)
      have h₀ : ((r.2.1 / 4 : ℝ) : UnitAddCircle) = ((r'.2.1 / 4 : ℝ) : UnitAddCircle) :=
        congrFun h' 0
      rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (a := -1 / 2)
        (by constructor <;> linarith [r.2.2.1, r.2.2.2])
        (by constructor <;> linarith [r'.2.2.1, r'.2.2.2])] at h₀
      linarith
    · exact absurd (congrFun h' 0) (quarter_ne (abs_lt.2 ⟨r.2.2.1, r.2.2.2⟩)
        (abs_lt.2 ⟨r'.2.2.1, r'.2.2.2⟩))
  · refine Eq.trans ?_ (congrArg Subtype.val (foldedTorusHomeomorph.apply_symm_apply x))
    simp only [d, zero_div, AddCircle.coe_zero]
    exact (foldedTorusHomeomorph_apply _).symm

end KleinBottleTimesCircle

end Canon

end
