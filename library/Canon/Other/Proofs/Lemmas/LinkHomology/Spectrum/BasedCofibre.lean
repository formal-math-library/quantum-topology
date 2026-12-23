import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.StableEquivalence
import Canon.Other.Proofs.Lemmas.Topology.BasedMappingCone
import Mathlib.Topology.Order.ProjIcc

/-!
# Cofibre sequences of based spaces

For a based inclusion with the based homotopy extension property and its quotient: if the smaller
space is contractible the projection is a based homotopy equivalence, if the quotient is
contractible the inclusion becomes one after one suspension, and if the middle space is
contractible the quotient is the suspension of the smaller space. The homotopies are explicit
formulas on the mapping cone.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval
open Set Topology

variable {A X Q Y Z : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Q]
  [TopologicalSpace Y] [TopologicalSpace Z]

/-- The identity is homotopic to the constant map at the base point, keeping the base point. -/
def IsBasedContractible (x₀ : X) : Prop :=
  (ContinuousMap.id X).HomotopicRel (ContinuousMap.const X x₀) {x₀}

/-- A family of paths starting at `f` and ending at `g` that is constant at the base point is a
based homotopy. -/
theorem homotopicRel_of_paths {f g : C(X, Y)} {x₀ : X} (G : C(X, C(I, Y)))
    (h₀ : ∀ x, G x 0 = f x) (h₁ : ∀ x, G x 1 = g x) (hb : ∀ τ, G x₀ τ = f x₀) :
    f.HomotopicRel g {x₀} :=
  ⟨{ toFun := fun p => G p.2 p.1
     continuous_toFun := (G.continuous.comp continuous_snd).eval continuous_fst
     map_zero_left := h₀
     map_one_left := h₁
     prop' := fun τ x hx => by
      obtain rfl : x = x₀ := hx
      exact hb τ }⟩

/-- The paths of a based contraction. -/
theorem IsBasedContractible.exists_paths {x₀ : X} (h : IsBasedContractible x₀) :
    ∃ K : C(X, C(I, X)), (∀ x, K x 0 = x) ∧ (∀ x, K x 1 = x₀) ∧ ∀ τ, K x₀ τ = x₀ := by
  obtain ⟨H⟩ := h
  exact ⟨ContinuousMap.curry ⟨fun p => H (p.2, p.1), H.continuous.comp continuous_swap⟩,
    fun x => H.apply_zero x, fun x => H.apply_one x, fun τ => H.eq_fst τ rfl⟩

/-- A space that is based homotopy equivalent to a contractible one is contractible. -/
theorem IsBasedContractible.of_equiv {x₀ : X} {y₀ : Y} (h : AreBasedHomotopyEquivalent x₀ y₀)
    (hy : IsBasedContractible y₀) : IsBasedContractible x₀ := by
  obtain ⟨f, g, hf, hg, hl, -⟩ := h
  obtain ⟨K, hK₀, hK₁, hKb⟩ := hy.exists_paths
  refine hl.symm.trans (homotopicRel_of_paths
    ⟨fun x => g.comp (K (f x)), (ContinuousMap.continuous_postcomp g).comp
      (K.continuous.comp f.continuous)⟩ (fun x => ?_) (fun x => ?_) fun τ => ?_)
  · exact congrArg g (hK₀ (f x))
  · exact (congrArg g (hK₁ (f x))).trans hg
  · show g (K (f x₀) τ) = g (f x₀)
    rw [hf, hKb]

/-- The time `r τ`, cut off at the ends of the interval. -/
def scaleTime (r : ℝ) (τ : I) : I := projIcc 0 1 zero_le_one (r * τ)

@[fun_prop]
theorem continuous_scaleTime {T : Type*} [TopologicalSpace T] {r : T → ℝ} {τ : T → I}
    (hr : Continuous r) (hτ : Continuous τ) : Continuous fun z => scaleTime (r z) (τ z) :=
  continuous_projIcc.comp (hr.mul (continuous_subtype_val.comp hτ))

theorem scaleTime_zero (r : ℝ) : scaleTime r 0 = 0 :=
  projIcc_of_le_left _ (by simp)

theorem scaleTime_one {r : ℝ} (hr : 1 ≤ r) : scaleTime r 1 = 1 :=
  projIcc_of_right_le _ (by simpa using hr)

theorem scaleTime_one_left (τ : I) : scaleTime 1 τ = τ :=
  (congrArg (projIcc 0 1 zero_le_one) (one_mul (τ : ℝ))).trans (projIcc_val _ τ)

theorem scaleTime_zero_left (τ : I) : scaleTime 0 τ = 0 :=
  projIcc_of_le_left _ (by simp)

theorem scaleTime_scaleTime {r s : ℝ} (hr : 1 ≤ r) (hs : 0 ≤ s) (τ : I) :
    scaleTime r (scaleTime s τ) = scaleTime (r * s) τ := by
  have h0 : 0 ≤ s * τ := mul_nonneg hs τ.2.1
  rcases le_total (s * τ) 1 with h | h
  · rw [scaleTime, scaleTime, projIcc_of_mem _ ⟨h0, h⟩, scaleTime, mul_assoc]
  · rw [show scaleTime s τ = 1 from projIcc_of_right_le _ h, scaleTime_one hr]
    refine (projIcc_of_right_le _ ?_).symm
    nlinarith

namespace IteratedSuspension

/-- A point of a reduced suspension. -/
def point (x₀ : X) (x : X) (τ : I) : IteratedSuspension 1 X x₀ := Quot.mk _ (.inl (x, fun _ => τ))

theorem point_base_left {x₀ : X} (τ : I) : point x₀ x₀ τ = base 1 X x₀ :=
  Quot.sound ⟨_, rfl, rfl, .inl rfl⟩

theorem point_zero {x₀ : X} (x : X) : point x₀ x 0 = base 1 X x₀ :=
  Quot.sound ⟨_, rfl, rfl, .inr ⟨0, .inl rfl⟩⟩

theorem point_one {x₀ : X} (x : X) : point x₀ x 1 = base 1 X x₀ :=
  Quot.sound ⟨_, rfl, rfl, .inr ⟨0, .inr rfl⟩⟩

theorem exists_point {x₀ : X} (z : IteratedSuspension 1 X x₀) :
    (∃ x τ, point x₀ x τ = z) ∨ z = base 1 X x₀ := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨x, t⟩ | u
    · refine .inl ⟨x, t 0, congrArg (fun t => (Quot.mk _ (Sum.inl (x, t)) :
        IteratedSuspension 1 X x₀)) (funext fun i => congrArg t (Subsingleton.elim 0 i))⟩
    · exact .inr rfl

theorem continuous_point (x₀ : X) : Continuous fun p : X × I => point x₀ p.1 p.2 :=
  continuous_quot_mk.comp (continuous_inl.comp
    (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)))

/-- A map out of a reduced suspension. -/
def desc {x₀ : X} (f : C(X × I, Z)) (z₀ : Z) (h₀ : ∀ x, f (x, 0) = z₀)
    (h₁ : ∀ x, f (x, 1) = z₀) (hb : ∀ τ, f (x₀, τ) = z₀) : C(IteratedSuspension 1 X x₀, Z) where
  toFun := Quot.lift (Sum.elim (fun p => f (p.1, p.2 0)) fun _ => z₀) (by
    rintro _ _ ⟨⟨x, t⟩, rfl, rfl, rfl | ⟨i, hi⟩⟩
    · exact hb _
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [Sum.elim_inl, Sum.elim_inr]
      rcases hi with hi | hi
      · rw [show t 0 = 0 from hi, h₀]
      · rw [show t 0 = 1 from hi, h₁])
  continuous_toFun := continuous_quot_lift _ (continuous_sumElim.2
    ⟨f.continuous.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)),
      continuous_const⟩)

/-- Maps out of a reduced suspension are based homotopic if the homotopy is given on the points
and is constant at both ends and at the base point. -/
theorem homotopicRel_of_points {x₀ : X} {f g : C(IteratedSuspension 1 X x₀, Z)}
    (S : C((X × I) × I, Z)) (h₀ : ∀ x τ, S ((x, τ), 0) = f (point x₀ x τ))
    (h₁ : ∀ x τ, S ((x, τ), 1) = g (point x₀ x τ))
    (hs : ∀ x μ, S ((x, 0), μ) = f (base 1 X x₀)) (he : ∀ x μ, S ((x, 1), μ) = f (base 1 X x₀))
    (hb : ∀ τ μ, S ((x₀, τ), μ) = f (base 1 X x₀)) : f.HomotopicRel g {base 1 X x₀} := by
  let G := desc (x₀ := x₀) S.curry (.const I (f (base 1 X x₀)))
    (fun x => ContinuousMap.ext (hs x)) (fun x => ContinuousMap.ext (he x))
    fun τ => ContinuousMap.ext (hb τ)
  refine homotopicRel_of_paths G (fun z => ?_) (fun z => ?_) fun μ => rfl
  · rcases exists_point z with ⟨x, τ, rfl⟩ | rfl
    · exact h₀ x τ
    · rfl
  · rcases exists_point z with ⟨x, τ, rfl⟩ | rfl
    · exact h₁ x τ
    · show f (base 1 X x₀) = g (base 1 X x₀)
      rw [← point_base_left (x₀ := x₀) 0, ← h₁, hb, point_base_left]

/-- Running through the suspension coordinate faster is homotopic to the identity. -/
theorem homotopicRel_id_of_scale {x₀ : X} {f : C(IteratedSuspension 1 X x₀,
    IteratedSuspension 1 X x₀)} {r : ℝ} (hr : 1 ≤ r) (hb : f (base 1 X x₀) = base 1 X x₀)
    (hf : ∀ x τ, f (point x₀ x τ) = point x₀ x (scaleTime r τ)) :
    f.HomotopicRel (ContinuousMap.id _) {base 1 X x₀} :=
  homotopicRel_of_points
    ⟨fun p => point x₀ p.1.1 (scaleTime (r + p.2 * (1 - r)) p.1.2),
      (continuous_point x₀).comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_scaleTime (by fun_prop) (by fun_prop)))⟩
    (fun x τ => by simp [hf]) (fun x τ => by simp [scaleTime_one_left])
    (fun x μ => by simp [scaleTime_zero, point_zero, hb])
    (fun x μ => by
      have : 1 ≤ r + (μ : ℝ) * (1 - r) := by nlinarith [μ.2.1, μ.2.2]
      simp [scaleTime_one this, point_one, hb])
    (fun τ μ => by simp [point_base_left, hb])

end IteratedSuspension

/-- `i` followed by `q` is a based cofibre sequence: `q` collapses the image of `i` and nothing
more, and `i` has the based homotopy extension property. -/
structure IsCofibreSequence (i : C(A, X)) (q : C(X, Q)) (a₀ : A) (x₀ : X) (q₀ : Q) : Prop where
  incl_base : i a₀ = x₀
  proj_base : q x₀ = q₀
  proj_incl : ∀ a, q (i a) = q₀
  surjective : Function.Surjective q
  exists_factor : ∀ {Z : Type} [TopologicalSpace Z] (f : C(X, Z)), (∀ a, f (i a) = f x₀) →
    ∃ g : C(Q, Z), g.comp q = f
  exists_extension : ∀ {Z : Type} [TopologicalSpace Z] (f : C(X, Z)) (H : C(A, C(I, Z))),
    (∀ a, H a 0 = f (i a)) → (∀ τ, H a₀ τ = f x₀) →
      ∃ G : C(X, C(I, Z)), (∀ x, G x 0 = f x) ∧ ∀ a, G (i a) = H a

variable {i : C(A, X)} {q : C(X, Q)} {a₀ : A} {x₀ : X} {q₀ : Q}

/-- The collapse of the target, onto the reduced suspension. -/
def _root_.Canon.MappingCone.collapse (i : C(A, X)) (a₀ : A) (x₀ : X) :
    C(MappingCone i a₀ x₀, IteratedSuspension 1 A a₀) :=
  MappingCone.desc (.const X (IteratedSuspension.base 1 A a₀))
    ⟨fun p => IteratedSuspension.point a₀ p.1 p.2, IteratedSuspension.continuous_point a₀⟩
    IteratedSuspension.point_zero IteratedSuspension.point_one IteratedSuspension.point_base_left


namespace IsCofibreSequence

open IteratedSuspension MappingCone

variable (h : IsCofibreSequence i q a₀ x₀ q₀)
include h

/-- The cone lines extend to a homotopy of the inclusion of the target whose end factors through
the quotient. -/
theorem exists_cone_extension : ∃ (G : C(X, C(I, MappingCone i a₀ x₀)))
    (g : C(Q, MappingCone i a₀ x₀)), (∀ x, G x 0 = ofTarget i a₀ x₀ x) ∧
      (∀ a τ, G (i a) τ = ofLine i a₀ x₀ (a, τ)) ∧ ∀ x, g (q x) = G x 1 := by
  obtain ⟨G, hG₀, hG⟩ := h.exists_extension (ofTarget i a₀ x₀) (ofLine i a₀ x₀).curry
    (fun a => Quot.sound ⟨a, 0, rfl, .inl ⟨rfl, rfl⟩⟩)
    (fun τ => Quot.sound ⟨a₀, τ, rfl, .inr ⟨.inr rfl, rfl⟩⟩)
  have hone : ∀ a, G (i a) 1 = ofTarget i a₀ x₀ x₀ := fun a => by
    rw [hG]
    exact Quot.sound ⟨a, 1, rfl, .inr ⟨.inl rfl, rfl⟩⟩
  obtain ⟨g, hg⟩ := h.exists_factor (⟨fun x => G x 1, G.continuous.eval continuous_const⟩ :
    C(X, MappingCone i a₀ x₀)) fun a => (hone a).trans (h.incl_base ▸ hone a₀).symm
  exact ⟨G, g, hG₀, fun a τ => by rw [hG]; rfl, fun x => congr($hg x)⟩

/-- If the smaller space is contractible, the projection is a based homotopy equivalence. -/
theorem areBasedHomotopyEquivalent_proj (hA : IsBasedContractible a₀) :
    AreBasedHomotopyEquivalent x₀ q₀ := by
  obtain ⟨K, hK₀, hK₁, hKb⟩ := hA.exists_paths
  obtain ⟨G, hG₀, hG⟩ := h.exists_extension (ContinuousMap.id X)
    ⟨fun a => i.comp (K a), (ContinuousMap.continuous_postcomp i).comp K.continuous⟩
    (fun a => congrArg i (hK₀ a)) fun τ => (congrArg i (hKb τ)).trans h.incl_base
  have hG' : ∀ a τ, G (i a) τ = i (K a τ) := fun a τ => congr($(hG a) τ)
  have hGb : ∀ τ, G x₀ τ = x₀ := fun τ =>
    (congrArg (fun x => G x τ) h.incl_base.symm).trans
      ((hG' a₀ τ).trans ((congrArg i (hKb τ)).trans h.incl_base))
  obtain ⟨g, hg⟩ := h.exists_factor ⟨fun x => G x 1, G.continuous.eval continuous_const⟩
    fun a => show G (i a) 1 = G x₀ 1 by rw [hG', hK₁, h.incl_base, hGb]
  obtain ⟨L, hL⟩ := h.exists_factor ⟨fun x => q.comp (G x), (ContinuousMap.continuous_postcomp
    q).comp G.continuous⟩ fun a => ContinuousMap.ext fun τ => by
      show q (G (i a) τ) = q (G x₀ τ)
      rw [hG', h.proj_incl, hGb, h.proj_base]
  have hgq : ∀ x, g (q x) = G x 1 := fun x => congr($hg x)
  have hLq : ∀ x τ, L (q x) τ = q (G x τ) := fun x τ => congr($hL x τ)
  refine ⟨q, g, h.proj_base, ?_, (homotopicRel_of_paths G hG₀ (fun x => (hgq x).symm) hGb).symm,
    (homotopicRel_of_paths (f := ContinuousMap.id Q) (g := q.comp g) (x₀ := q₀) L ?_ ?_ ?_).symm⟩
  · rw [← h.proj_base, hgq, hGb]
  · intro y
    obtain ⟨x, rfl⟩ := h.surjective y
    rw [hLq]
    exact congrArg q (hG₀ x)
  · intro y
    obtain ⟨x, rfl⟩ := h.surjective y
    rw [hLq]
    exact congrArg q (hgq x).symm
  · intro τ
    rw [← h.proj_base, hLq, hGb]
    rfl

/-- If the quotient is contractible, the inclusion is a based homotopy equivalence after one
suspension. -/
theorem areBasedHomotopyEquivalent_suspension (hQ : IsBasedContractible q₀) :
    AreBasedHomotopyEquivalent (IteratedSuspension.base 1 A a₀)
      (IteratedSuspension.base 1 X x₀) := by
  obtain ⟨K, hK₀, hK₁, hKb⟩ := hQ.exists_paths
  obtain ⟨G, g, hG₀, hG, hg⟩ := h.exists_cone_extension
  have hq₀ : g q₀ = ofTarget i a₀ x₀ x₀ := by
    rw [← h.proj_base, hg]
    exact (congrArg (fun x => G x 1) h.incl_base.symm).trans ((hG a₀ 1).trans
      (Quot.sound ⟨a₀, 1, rfl, .inr ⟨.inl rfl, rfl⟩⟩))
  -- the contraction of the inclusion of the target into the cone
  let N : C(X × I, MappingCone i a₀ x₀) :=
    ⟨fun p => if (p.2 : ℝ) ≤ 1 / 2 then G p.1 (scaleTime 2 p.2)
      else g (K (q p.1) (projIcc 0 1 zero_le_one (2 * p.2 - 1))), by
      refine continuous_if_le (by fun_prop) continuous_const ?_ ?_ fun p hp => ?_
      · exact ((G.continuous.comp continuous_fst).eval (by fun_prop)).continuousOn
      · exact (g.continuous.comp (((K.continuous.comp (q.continuous.comp continuous_fst))).eval
          (continuous_projIcc.comp (by fun_prop)))).continuousOn
      · rw [show scaleTime 2 p.2 = 1 from projIcc_of_right_le _ (by rw [hp]; norm_num),
          projIcc_of_le_left _ (by rw [hp]; norm_num), ← hg]
        exact congrArg g (hK₀ _).symm⟩
  have hN₀ : ∀ x, N (x, 0) = ofTarget i a₀ x₀ x := fun x => by
    simp [N, scaleTime_zero, hG₀]
  have hN₁ : ∀ x, N (x, 1) = ofTarget i a₀ x₀ x₀ := fun x => by
    simp [N]
    norm_num [hK₁, hq₀]
  have hNA : ∀ a τ, N (i a, τ) = ofLine i a₀ x₀ (a, scaleTime 2 τ) := fun a τ => by
    by_cases hτ : (τ : ℝ) ≤ 1 / 2
    · exact (if_pos hτ).trans (hG a _)
    · refine (if_neg hτ).trans ?_
      rw [h.proj_incl, hKb, hq₀, show scaleTime 2 τ = 1 from projIcc_of_right_le _ (by linarith)]
      exact (Quot.sound ⟨a, 1, rfl, .inr ⟨.inl rfl, rfl⟩⟩).symm
  have hNb : ∀ τ, N (x₀, τ) = ofTarget i a₀ x₀ x₀ := fun τ => by
    exact (congrArg (fun x => N (x, τ)) h.incl_base.symm).trans ((hNA a₀ τ).trans
      (Quot.sound ⟨a₀, _, rfl, .inr ⟨.inr rfl, rfl⟩⟩))
  let π := collapse i a₀ x₀
  have hπ₀ : π (ofTarget i a₀ x₀ x₀) = IteratedSuspension.base 1 A a₀ := rfl
  let back : C(IteratedSuspension 1 X x₀, IteratedSuspension 1 A a₀) :=
    IteratedSuspension.desc ⟨fun p => π (N (p.1, scaleTime 2 p.2)),
      π.continuous.comp (N.continuous.comp (continuous_fst.prodMk
        (continuous_scaleTime continuous_const continuous_snd)))⟩
      (IteratedSuspension.base 1 A a₀)
      (fun x => by simp [scaleTime_zero, hN₀]; rfl)
      (fun x => by simp [scaleTime_one, hN₁, hπ₀])
      (fun τ => by simp [hNb, hπ₀])
  let forth := IteratedSuspension.map 1 i h.incl_base
  -- the null homotopy of the composite of the collapse with the suspended inclusion
  let nullH : C(MappingCone i a₀ x₀, C(I, IteratedSuspension 1 X x₀)) :=
    MappingCone.desc (ContinuousMap.curry ⟨fun p => point x₀ p.1 p.2, continuous_point x₀⟩)
      (ContinuousMap.curry ⟨fun p => point x₀ (i p.1.1) (max p.1.2 p.2),
        (continuous_point x₀).comp
            (((i.continuous.comp (continuous_fst.comp continuous_fst))).prodMk
          (by fun_prop))⟩)
      (fun a => ContinuousMap.ext fun μ => congrArg (point x₀ (i a))
        (max_eq_right (unitInterval.nonneg μ)))
      (fun a => ContinuousMap.ext fun μ => by
        show point x₀ (i a) (max 1 μ) = point x₀ x₀ μ
        rw [max_eq_left (show μ ≤ (1 : I) from μ.2.2), point_one, point_base_left])
      fun τ => ContinuousMap.ext fun μ => by
        show point x₀ (i a₀) (max τ μ) = point x₀ x₀ μ
        rw [h.incl_base, point_base_left, point_base_left]
  have hnullHπ : ∀ y, nullH y 0 = forth (π y) := by
    refine Quot.ind ?_
    rintro (⟨a, s⟩ | x)
    · show point x₀ (i a) (max s 0) = point x₀ (i a) s
      rw [max_eq_left (show (0 : I) ≤ s from s.2.1)]
    · exact point_zero x
  refine ⟨forth, back, rfl, rfl, ?_, ?_⟩
  · refine homotopicRel_id_of_scale (r := 4) (by norm_num) rfl fun a τ => ?_
    show π (N (i a, scaleTime 2 τ)) = _
    rw [hNA, scaleTime_scaleTime (by norm_num) (by norm_num)]
    norm_num
    rfl
  · refine ContinuousMap.HomotopicRel.trans (homotopicRel_of_points
      (g := IteratedSuspension.desc ⟨fun p : X × I => point x₀ p.1 (scaleTime 2 p.2),
        (continuous_point x₀).comp
          (continuous_fst.prodMk (continuous_scaleTime continuous_const continuous_snd))⟩
        (IteratedSuspension.base 1 X x₀) (fun x => by simp [scaleTime_zero, point_zero])
        (fun x => by simp [scaleTime_one, point_one]) fun τ => point_base_left _)
      ⟨fun p => nullH (N (p.1.1, scaleTime (2 * (1 - p.2)) p.1.2)) (scaleTime (2 * p.2) p.1.2),
        (nullH.continuous.comp (N.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          (by fun_prop)))).eval (by fun_prop)⟩ (fun x τ => ?_) (fun x τ => ?_)
      (fun x μ => ?_) (fun x μ => ?_) fun τ μ => ?_)
      (homotopicRel_id_of_scale (r := 2) (by norm_num) rfl fun x τ => rfl)
    · show nullH (N (x, scaleTime (2 * (1 - ((0 : I) : ℝ))) τ)) (scaleTime (2 * ((0 : I) : ℝ)) τ) =
          _
      simp only [Set.Icc.coe_zero, sub_zero, mul_one, mul_zero, scaleTime_zero_left, hnullHπ]
      rfl
    · show nullH (N (x, scaleTime (2 * (1 - ((1 : I) : ℝ))) τ)) (scaleTime (2 * ((1 : I) : ℝ)) τ) =
          _
      simp only [Set.Icc.coe_one, sub_self, mul_one, mul_zero, scaleTime_zero_left, hN₀]
      rfl
    · show nullH (N (x, scaleTime _ 0)) (scaleTime _ 0) = _
      rw [scaleTime_zero, scaleTime_zero, hN₀]
      exact point_zero x
    · show nullH (N (x, scaleTime (2 * (1 - (μ : ℝ))) 1)) (scaleTime (2 * (μ : ℝ)) 1) = _
      rcases le_total (μ : ℝ) (1 / 2) with hμ | hμ
      · rw [scaleTime_one (r := 2 * (1 - (μ : ℝ))) (by linarith), hN₁]
        exact point_base_left _
      · rw [scaleTime_one (r := 2 * (μ : ℝ)) (by linarith)]
        generalize N (x, _) = y
        revert y
        refine Quot.ind ?_
        rintro (⟨a, s⟩ | x')
        · show point x₀ (i a) (max s 1) = _
          rw [max_eq_right (show s ≤ (1 : I) from s.2.2), point_one]
          rfl
        · exact point_one x'
    · show nullH (N (x₀, _)) _ = _
      rw [hNb]
      exact point_base_left _

/-- If the middle space is contractible, the quotient is based homotopy equivalent to the
suspension of the smaller space. -/
theorem areBasedHomotopyEquivalent_boundary (hX : IsBasedContractible x₀) :
    AreBasedHomotopyEquivalent q₀ (IteratedSuspension.base 1 A a₀) := by
  obtain ⟨K, hK₀, hK₁, hKb⟩ := hX.exists_paths
  obtain ⟨G, g, hG₀, hG, hg⟩ := h.exists_cone_extension
  let π := collapse i a₀ x₀
  have hGb : ∀ τ, G x₀ τ = ofTarget i a₀ x₀ x₀ := fun τ => by
    exact (congrArg (fun x => G x τ) h.incl_base.symm).trans ((hG a₀ τ).trans
      (Quot.sound ⟨a₀, τ, rfl, .inr ⟨.inr rfl, rfl⟩⟩))
  let ψ : C(IteratedSuspension 1 A a₀, Q) :=
    IteratedSuspension.desc ⟨fun p => q (K (i p.1) (σ p.2)),
      q.continuous.comp ((K.continuous.comp (i.continuous.comp continuous_fst)).eval
        (unitInterval.continuous_symm.comp continuous_snd))⟩ q₀
      (fun a => by simp [hK₁, h.proj_base]) (fun a => by simp [hK₀, h.proj_incl])
      (fun τ => by simp [h.incl_base, hKb, h.proj_base])
  -- from the map that collapses the lines to the composite through the suspension
  let Θ : C(MappingCone i a₀ x₀, C(I, Q)) :=
    MappingCone.desc (⟨fun x => q.comp (K x), (ContinuousMap.continuous_postcomp q).comp
        K.continuous⟩)
      (ContinuousMap.curry ⟨fun p : (A × I) × I => q (K (i p.1.1) (σ p.1.2 * p.2)),
        q.continuous.comp ((K.continuous.comp (i.continuous.comp
          (continuous_fst.comp continuous_fst))).eval (Continuous.subtype_mk (by fun_prop) _))⟩)
      (fun a => ContinuousMap.ext fun ν => by
        show q (K (i a) (σ 0 * ν)) = q (K (i a) ν)
        rw [unitInterval.symm_zero, one_mul])
      (fun a => ContinuousMap.ext fun ν => by
        show q (K (i a) (σ 1 * ν)) = q (K x₀ ν)
        rw [unitInterval.symm_one, zero_mul, hK₀, h.proj_incl, hKb, h.proj_base])
      fun τ => ContinuousMap.ext fun ν => by
        show q (K (i a₀) _) = q (K x₀ ν)
        rw [h.incl_base, hKb, hKb]
  obtain ⟨L, hL⟩ := h.exists_factor (⟨fun x => ContinuousMap.comp ⟨fun y => Θ y 0,
      Θ.continuous.eval continuous_const⟩ (G x), (ContinuousMap.continuous_postcomp _).comp
        G.continuous⟩ : C(X, C(I, Q))) fun a => ContinuousMap.ext fun τ => by
    show Θ (G (i a) τ) 0 = Θ (G x₀ τ) 0
    rw [hG, hGb]
    show q (K (i a) (σ τ * 0)) = q (K x₀ 0)
    rw [mul_zero, hK₀, hK₀, h.proj_incl, h.proj_base]
  have hLq : ∀ x τ, L (q x) τ = Θ (G x τ) 0 := fun x τ => congr($hL x τ)
  have hgb : g q₀ = ofTarget i a₀ x₀ x₀ := by rw [← h.proj_base, hg, hGb]
  refine ⟨π.comp g, ψ, by simp only [ContinuousMap.comp_apply, hgb]; rfl, rfl, ?_, ?_⟩
  · refine ((homotopicRel_of_paths (f := ContinuousMap.id Q)
      (g := ⟨fun y => Θ (g y) 0, (Θ.continuous.comp g.continuous).eval continuous_const⟩)
      (x₀ := q₀) L ?_ ?_ ?_).trans (homotopicRel_of_paths (Θ.comp g) (fun _ => rfl) ?_ ?_)).symm
    · intro y
      obtain ⟨x, rfl⟩ := h.surjective y
      rw [hLq, hG₀]
      exact congrArg q (hK₀ x)
    · intro y
      obtain ⟨x, rfl⟩ := h.surjective y
      rw [hLq, ← hg]
      rfl
    · intro τ
      rw [← h.proj_base, hLq, hGb]
      exact (congrArg q (hKb 0)).trans rfl
    · intro y
      show Θ (g y) 1 = ψ (π (g y))
      generalize g y = z
      revert z
      refine Quot.ind ?_
      rintro (⟨a, s⟩ | x)
      · show q (K (i a) (σ s * 1)) = q (K (i a) (σ s))
        rw [mul_one]
      · exact (congrArg q (hK₁ x)).trans h.proj_base
    · intro ν
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hgb]
      show q (K x₀ ν) = q (K x₀ 0)
      rw [hKb, hKb]
  · refine (homotopicRel_of_points
      ⟨fun p => π (G (K (i p.1.1) (projIcc 0 1 zero_le_one ((1 - p.1.2) * min (1 : ℝ) (2 * p.2))))
        (projIcc 0 1 zero_le_one (p.1.2 + (1 - p.1.2) * max 0 (2 * (p.2 : ℝ) - 1)))),
        π.continuous.comp ((G.continuous.comp (((K.continuous.comp (i.continuous.comp
          (continuous_fst.comp continuous_fst)))).eval
              (continuous_projIcc.comp (by fun_prop)))).eval
            (continuous_projIcc.comp (by fun_prop)))⟩
      (fun a τ => ?_) (fun a τ => ?_) (fun a μ => ?_) (fun a μ => ?_) fun τ μ => ?_).symm
    · show π (G (K (i a) _) _) = IteratedSuspension.point a₀ a τ
      simp [hK₀, hG]
      rfl
    · show π (G (K (i a) _) _) = π (g (q (K (i a) (σ τ))))
      rw [hg]
      norm_num
      exact congrArg (fun t => π (G (K (i a) t) 1)) (projIcc_of_mem _ (σ τ).2)
    · show π (G (K (i a) _) _) = IteratedSuspension.base 1 A a₀
      rcases le_total (μ : ℝ) (1 / 2) with hμ | hμ
      · norm_num [max_eq_left (by linarith : 2 * (μ : ℝ) - 1 ≤ 0)]
        simp [hG₀]
        rfl
      · rw [show projIcc (0 : ℝ) 1 zero_le_one ((1 - ((0 : I) : ℝ)) * min (1 : ℝ) (2 * μ)) = 1 from
          projIcc_of_right_le _ (by simp only
              [Set.Icc.coe_zero, min_eq_left (by linarith : (1 : ℝ) ≤ 2 * μ)]; norm_num), hK₁, hGb]
        rfl
    · show π (G (K (i a) _) _) = IteratedSuspension.base 1 A a₀
      norm_num
      simp [hK₀, hG]
      exact IteratedSuspension.point_one a
    · show π (G (K (i a₀) _) _) = IteratedSuspension.base 1 A a₀
      rw [h.incl_base, hKb, hGb]
      rfl

end IsCofibreSequence

end Canon.LinkHomology

end
