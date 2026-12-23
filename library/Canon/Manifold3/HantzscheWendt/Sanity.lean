/-
Tests of the Hantzsche–Wendt manifold.
-/
import Canon.Lemmas.Manifold.HantzscheWendt
import Canon.Lemmas.Topology.CircleDegree
import Canon.Manifold3.HalfTurnManifold
import Canon.Manifold3.HantzscheWendt

/-!
# Tests of the Hantzsche–Wendt manifold

The quotient of the flat 3-torus by the two screw motions satisfies the definition; every map
from such a space to the circle lifts to the line, so neither the 3-torus nor, trivially, a point
is one, nor the half-turn manifold; it is connected.  The orbit relation is a free and discrete
equivalence; the projection from `ℝ³` is a local homeomorphism, and the space it defines is
unique, a closed orientable 3-manifold, covered four times by the 3-torus.
-/

namespace Manifold3.HantzscheWendtTests

open Real Topology
open scoped Manifold

noncomputable section

/-- The projection of `ℝ³` onto the quotient of the 3-torus by the screw motions. -/
def proj (x : Fin 3 → ℝ) : Manifold.HantzscheWendt :=
  Manifold.HantzscheWendt.proj (WithLp.toLp 2 x)

/-- The quotient of the 3-torus by the screw motions is the Hantzsche–Wendt manifold. -/
theorem flat_quotient : IsHantzscheWendt Manifold.HantzscheWendt := by
  refine ⟨proj, ?_, fun x y => ?_⟩
  · exact (Manifold.HantzscheWendt.isLocalHomeomorph_proj.isOpenMap.isQuotientMap
      Manifold.HantzscheWendt.isLocalHomeomorph_proj.continuous
      Manifold.HantzscheWendt.proj_surjective).comp
      (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.isQuotientMap
  · refine Manifold.HantzscheWendt.proj_eq_proj_iff_exists.trans ?_
    constructor
    · rintro (h | ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ |
        ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩)
      · obtain ⟨a, ha⟩ := h 0
        obtain ⟨b, hb⟩ := h 1
        obtain ⟨c, hc⟩ := h 2
        refine ⟨![a, b, c], Or.inl (funext fun i => ?_)⟩
        fin_cases i <;> simp <;> linarith
      · refine ⟨![a, b, c], Or.inr (Or.inl (funext fun i => ?_))⟩
        fin_cases i <;> simp <;> linarith
      · refine ⟨![a, b, c], Or.inr (Or.inr (Or.inl (funext fun i => ?_)))⟩
        fin_cases i <;> simp <;> linarith
      · refine ⟨![a, b, c], Or.inr (Or.inr (Or.inr (funext fun i => ?_)))⟩
        fin_cases i <;> simp <;> linarith
    · rintro ⟨n, rfl | rfl | rfl | rfl⟩
      · exact Or.inl fun i => ⟨n i, by fin_cases i <;> simp⟩
      · exact Or.inr (Or.inl ⟨⟨n 0, by simp; ring⟩, ⟨n 1, by simp; ring⟩, ⟨n 2, by simp⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨n 0, by simp⟩, ⟨n 1, by simp; ring⟩, ⟨n 2, by simp; ring⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨n 0, by simp; ring⟩, ⟨n 1, by simp⟩, ⟨n 2, by simp; ring⟩⟩))

/-- The notion is a topological invariant. -/
theorem of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : IsHantzscheWendt X) : IsHantzscheWendt Y := by
  obtain ⟨f, hf, hf'⟩ := h
  exact ⟨e ∘ f, e.isQuotientMap.comp hf, fun x y => e.injective.eq_iff.trans (hf' x y)⟩

/-- The three screw motions, and the translations. -/
theorem rel_generators (x : Fin 3 → ℝ) :
    hantzscheWendtRel x ![x 0 + 1, x 1, x 2] ∧
      hantzscheWendtRel x ![x 0 + 1 / 2, -x 1 + 1 / 2, -x 2] ∧
      hantzscheWendtRel x ![-x 0, x 1 + 1 / 2, -x 2 + 1 / 2] ∧
      hantzscheWendtRel x ![-x 0 + 1 / 2, -x 1, x 2 + 1 / 2] := by
  refine ⟨⟨![1, 0, 0], Or.inl ?_⟩, ⟨0, Or.inr (Or.inl ?_)⟩, ⟨0, Or.inr (Or.inr (Or.inl ?_))⟩,
    ⟨0, Or.inr (Or.inr (Or.inr ?_))⟩⟩ <;>
    (funext i; fin_cases i <;> simp)

/-- Half a period along an axis is no symmetry, and the group acts freely at the origin. -/
theorem not_rel_half_period :
    ¬hantzscheWendtRel 0 ![1 / 2, 0, 0] ∧ ¬hantzscheWendtRel 0 ![0, 1 / 2, 0] ∧
      ¬hantzscheWendtRel 0 ![0, 0, 1 / 2] := by
  have key : ∀ m : ℤ, (1 / 2 : ℝ) + m ≠ 0 ∧ (1 / 2 : ℝ) ≠ m := by
    intro m
    constructor <;> intro h
    · have h2 : (1 : ℤ) + 2 * m = 0 := by exact_mod_cast (show (1 : ℝ) + 2 * m = 0 by linarith)
      omega
    · have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast (show (1 : ℝ) = 2 * m by linarith)
      omega
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨n, h | h | h | h⟩ <;>
    · have e0 := congrFun h 0
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      simp at e0 e1 e2
      rcases key (n 0) with ⟨p0, q0⟩
      rcases key (n 1) with ⟨p1, q1⟩
      rcases key (n 2) with ⟨p2, q2⟩
      first
        | exact q0 (by linarith) | exact q1 (by linarith) | exact q2 (by linarith)
        | exact p0 (by linarith) | exact p1 (by linarith) | exact p2 (by linarith)

/-- The orbit relation is an equivalence: the screw motions generate no further motions. -/
theorem rel_equivalence : Equivalence hantzscheWendtRel := by
  obtain ⟨f, -, hf⟩ := flat_quotient
  exact ⟨fun x => (hf x x).1 rfl, fun h => (hf _ _).1 ((hf _ _).2 h).symm,
    fun h h' => (hf _ _).1 (((hf _ _).2 h).trans ((hf _ _).2 h'))⟩

/-- The group acts freely and discretely: a second point of an orbit differs from the first by at
least one half in some coordinate. -/
theorem rel_discrete (x y : Fin 3 → ℝ) (h : hantzscheWendtRel x y) (hne : y ≠ x) :
    ∃ i, 1 / 2 ≤ |y i - x i| := by
  have key : ∀ m : ℤ, (1 / 2 : ℝ) ≤ |1 / 2 + (m : ℝ)| := fun m => by
    rcases le_or_gt 0 m with hm | hm
    · have : (0 : ℝ) ≤ m := by exact_mod_cast hm
      exact le_abs.2 (Or.inl (by linarith))
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      exact le_abs.2 (Or.inr (by linarith))
  obtain ⟨n, rfl | rfl | rfl | rfl⟩ := h
  · have hn : ∃ i, n i ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hne (funext fun i => by fin_cases i <;> simp [h0])
    obtain ⟨i, hi⟩ := hn
    have h1 : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    exact ⟨i, by fin_cases i <;> simp at h1 ⊢ <;> linarith⟩
  · exact ⟨0, by simpa [add_sub_right_comm, add_assoc] using key (n 0)⟩
  · exact ⟨1, by simpa [add_sub_right_comm, add_assoc] using key (n 1)⟩
  · exact ⟨2, by simpa [add_sub_right_comm, add_assoc] using key (n 2)⟩

/-- The manifold is unique up to homeomorphism. -/
theorem nonempty_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsHantzscheWendt X) (hY : IsHantzscheWendt Y) : Nonempty (X ≃ₜ Y) := by
  obtain ⟨f, hf, hf'⟩ := hX
  obtain ⟨g, hg, hg'⟩ := hY
  let fc : C(Fin 3 → ℝ, X) := ⟨f, hf.continuous⟩
  let gc : C(Fin 3 → ℝ, Y) := ⟨g, hg.continuous⟩
  have h1 : Function.FactorsThrough gc fc := fun x y h => (hg' x y).2 ((hf' x y).1 h)
  have h2 : Function.FactorsThrough fc gc := fun x y h => (hf' x y).2 ((hg' x y).1 h)
  have e1 : ∀ x, (IsQuotientMap.lift (f := fc) hf gc h1) (f x) = g x := fun x =>
    congrArg (fun k : C(Fin 3 → ℝ, Y) => k x) (IsQuotientMap.lift_comp (f := fc) hf gc h1)
  have e2 : ∀ x, (IsQuotientMap.lift (f := gc) hg fc h2) (g x) = f x := fun x =>
    congrArg (fun k : C(Fin 3 → ℝ, X) => k x) (IsQuotientMap.lift_comp (f := gc) hg fc h2)
  refine ⟨⟨⟨IsQuotientMap.lift (f := fc) hf gc h1, IsQuotientMap.lift (f := gc) hg fc h2,
    fun q => ?_, fun q => ?_⟩, by fun_prop, by fun_prop⟩⟩
  · obtain ⟨x, rfl⟩ := hf.surjective q
    rw [e1, e2]
  · obtain ⟨x, rfl⟩ := hg.surjective q
    rw [e2, e1]

/-- It is a compact Hausdorff space. -/
theorem compact_t2 {X : Type*} [TopologicalSpace X] (h : IsHantzscheWendt X) :
    CompactSpace X ∧ T2Space X := by
  obtain ⟨e⟩ := nonempty_homeomorph flat_quotient h
  exact ⟨e.compactSpace, e.t2Space⟩

/-- Every map from the manifold to the circle lifts to the line: there is no infinite cyclic
quotient of its first homology. -/
theorem exists_lift_circle {X : Type*} [TopologicalSpace X] (h : IsHantzscheWendt X)
    (g : C(X, Circle)) : ∃ ψ : C(X, ℝ), ∀ x, g x = Circle.exp (ψ x) := by
  obtain ⟨f, hf, hf'⟩ := h
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (g (f 0))
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (g.comp ⟨f, hf.continuous⟩) (0 : Fin 3 → ℝ) e₀ he₀
  have hexp : ∀ x, Circle.exp (φ x) = g (f x) := congrFun hφ
  have step : ∀ a : C(Fin 3 → ℝ, Fin 3 → ℝ), (∀ x, f (a x) = f x) →
      ∃ c : ℝ, ∀ x, φ (a x) = φ x + c := fun a ha => by
    obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun x => φ (a x)) (G := φ) (by fun_prop)
      φ.continuous fun x => by rw [hexp, hexp, ha]
    exact ⟨_, hm⟩
  have trans : ∀ i : Fin 3, ∃ c : ℝ, ∀ x, φ (x + Pi.single i 1) = φ x + c := fun i =>
    step ⟨fun x => x + Pi.single i 1, by fun_prop⟩ fun x => ((hf' _ _).2 ⟨Pi.single i 1, Or.inl (by
      funext j; fin_cases i <;> fin_cases j <;> simp)⟩).symm
  obtain ⟨t₀, h₀⟩ := trans 0
  obtain ⟨t₁, h₁⟩ := trans 1
  obtain ⟨t₂, h₂⟩ := trans 2
  obtain ⟨a, ha⟩ := step ⟨fun x => ![x 0 + 1 / 2, -x 1 + 1 / 2, -x 2], by fun_prop⟩
    fun x => ((hf' _ _).2 (rel_generators x).2.1).symm
  obtain ⟨b, hb⟩ := step ⟨fun x => ![-x 0, x 1 + 1 / 2, -x 2 + 1 / 2], by fun_prop⟩
    fun x => ((hf' _ _).2 (rel_generators x).2.2.1).symm
  obtain ⟨c, hc⟩ := step ⟨fun x => ![-x 0 + 1 / 2, -x 1, x 2 + 1 / 2], by fun_prop⟩
    fun x => ((hf' _ _).2 (rel_generators x).2.2.2).symm
  simp only [ContinuousMap.coe_mk] at ha hb hc
  have flip : ∀ (i : Fin 3) (t u : ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ),
      (∀ x, φ (x + Pi.single i 1) = φ x + t) → (∀ x, φ (A x) = φ x + u) →
      (∀ x, A (x + Pi.single i 1) + Pi.single i 1 = A x) → t = 0 := fun i t u A ht hA hc => by
    have e1 := ht (A (0 + Pi.single i 1))
    rw [hc, hA, hA, ht] at e1
    linarith
  have z₁ : t₁ = 0 := flip 1 t₁ a _ h₁ ha fun x => by funext j; fin_cases j <;> simp <;> ring
  have z₂ : t₂ = 0 := flip 2 t₂ a _ h₂ ha fun x => by funext j; fin_cases j <;> simp
  have z₀ : t₀ = 0 := flip 0 t₀ b _ h₀ hb fun x => by funext j; fin_cases j <;> simp
  have square : ∀ (i : Fin 3) (t u : ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ),
      (∀ x, φ (x + Pi.single i 1) = φ x + t) → (∀ x, φ (A x) = φ x + u) →
      (∀ x, A (A x) = x + Pi.single i 1) → t = 0 → u = 0 := fun i t u A ht hA hc h0 => by
    have e1 := hA (A 0)
    rw [hc, hA, ht, h0] at e1
    linarith
  have za : a = 0 := square 0 t₀ a _ h₀ ha (fun x => by
    funext j; fin_cases j <;> simp <;> ring) z₀
  have zb : b = 0 := square 1 t₁ b _ h₁ hb (fun x => by
    funext j; fin_cases j <;> simp <;> ring) z₁
  have zc : c = 0 := square 2 t₂ c _ h₂ hc (fun x => by
    funext j; fin_cases j <;> simp <;> ring) z₂
  have lattice : ∀ (i : Fin 3) (m : ℤ) (x : Fin 3 → ℝ),
      φ (x + Pi.single i (m : ℝ)) = φ x := fun i m => by
    have h1 : ∀ x, φ (x + Pi.single i 1) = φ x := fun x => by
      fin_cases i
      · exact (h₀ x).trans (by rw [z₀, add_zero])
      · exact (h₁ x).trans (by rw [z₁, add_zero])
      · exact (h₂ x).trans (by rw [z₂, add_zero])
    induction m using Int.induction_on with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Int.cast_add, Int.cast_one, Pi.single_add, ← add_assoc, h1, ih]
    | pred k ih =>
      intro x
      rw [← h1, add_assoc, ← Pi.single_add, Int.cast_sub, Int.cast_one, sub_add_cancel, ih]
  have hper : ∀ (n : Fin 3 → ℤ) (x : Fin 3 → ℝ),
      φ ![x 0 + n 0, x 1 + n 1, x 2 + n 2] = φ x := fun n x => by
    rw [show ![x 0 + n 0, x 1 + n 1, x 2 + n 2] = x + Pi.single 0 (n 0 : ℝ) +
      Pi.single 1 (n 1 : ℝ) + Pi.single 2 (n 2 : ℝ) by funext j; fin_cases j <;> simp,
      lattice, lattice, lattice]
  have hfac : Function.FactorsThrough φ f := fun x y hxy => by
    obtain ⟨n, rfl | rfl | rfl | rfl⟩ := (hf' x y).1 hxy
    · exact (hper n x).symm
    · exact ((hper n _).trans ((ha x).trans (by rw [za, add_zero]))).symm
    · exact ((hper n _).trans ((hb x).trans (by rw [zb, add_zero]))).symm
    · exact ((hper n _).trans ((hc x).trans (by rw [zc, add_zero]))).symm
  let fc : C(Fin 3 → ℝ, X) := ⟨f, hf.continuous⟩
  have hfc : IsQuotientMap fc := hf
  refine ⟨hfc.lift φ hfac, fun q => ?_⟩
  obtain ⟨x, rfl⟩ := hf.surjective q
  have h1 : (hfc.lift φ hfac) (f x) = φ x :=
    congrArg (fun k : C(Fin 3 → ℝ, ℝ) => k x) (hfc.lift_comp φ hfac)
  rw [h1, hexp]

/-- The 3-torus is not the Hantzsche–Wendt manifold. -/
theorem not_torus : ¬IsHantzscheWendt (Circle × Circle × Circle) := fun h => by
  obtain ⟨ψ, hψ⟩ := exists_lift_circle h ContinuousMap.fst
  let ι : C(Circle, Circle × Circle × Circle) := ⟨fun z => (z, 1, 1), by fun_prop⟩
  have e : ContinuousMap.id Circle = Circle.exp.comp (ψ.comp ι) :=
    ContinuousMap.ext fun z => hψ (ι z)
  have hn : (ContinuousMap.id Circle).Nullhomotopic := by
    have h0 : (ψ.comp ι).Nullhomotopic := by
      simpa using (id_nullhomotopic ℝ).comp_left (ψ.comp ι)
    rw [e]
    exact h0.comp_right _
  have := Circle.degree_eq_zero_iff_nullhomotopic.2 hn
  rw [Circle.degree_id] at this
  exact one_ne_zero this

/-- The group acts freely: no screw motion, whatever integral translation follows it, fixes a
point, and no translation but the trivial one does. -/
theorem free (x : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    x ≠ ![x 0 + 1 / 2 + n 0, -x 1 + 1 / 2 + n 1, -x 2 + n 2] ∧
      x ≠ ![-x 0 + n 0, x 1 + 1 / 2 + n 1, -x 2 + 1 / 2 + n 2] ∧
      x ≠ ![-x 0 + 1 / 2 + n 0, -x 1 + n 1, x 2 + 1 / 2 + n 2] ∧
      (x = ![x 0 + n 0, x 1 + n 1, x 2 + n 2] → n = 0) := by
  have key : ∀ (a : ℝ) (m : ℤ), a ≠ a + 1 / 2 + m := fun a m h => by
    have h2 : (1 : ℤ) + 2 * m = 0 := by exact_mod_cast (show (1 : ℝ) + 2 * m = 0 by linarith)
    omega
  refine ⟨fun h => key (x 0) (n 0) ?_, fun h => key (x 1) (n 1) ?_, fun h => key (x 2) (n 2) ?_,
    fun h => ?_⟩
  · simpa using congrFun h 0
  · simpa using congrFun h 1
  · simpa using congrFun h 2
  · funext i
    have := congrFun h i
    fin_cases i <;> simpa using this

/-- The four motions carried to a point by an integral vector `n`. -/
def motion (n : Fin 3 → ℤ) : Fin 4 → (Fin 3 → ℝ) → Fin 3 → ℝ :=
  ![fun x => ![x 0 + n 0, x 1 + n 1, x 2 + n 2],
    fun x => ![x 0 + 1 / 2 + n 0, -x 1 + 1 / 2 + n 1, -x 2 + n 2],
    fun x => ![-x 0 + n 0, x 1 + 1 / 2 + n 1, -x 2 + 1 / 2 + n 2],
    fun x => ![-x 0 + 1 / 2 + n 0, -x 1 + n 1, x 2 + 1 / 2 + n 2]]

/-- The projection is a local homeomorphism: small balls meet each orbit once. -/
theorem isLocalHomeomorph {X : Type*} [TopologicalSpace X] {f : (Fin 3 → ℝ) → X}
    (hf : IsQuotientMap f) (hf' : ∀ x y, f x = f y ↔ hantzscheWendtRel x y) :
    IsLocalHomeomorph f := by
  have hopen : IsOpenMap f := fun V hV => by
    rw [← hf.isOpen_preimage]
    have : f ⁻¹' (f '' V) = ⋃ (n : Fin 3 → ℤ) (i : Fin 4), motion n i ⁻¹' V := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨x, hx, hxy⟩
        obtain ⟨n, h | h | h | h⟩ := (hf' y x).1 hxy.symm
        · refine ⟨n, 0, ?_⟩
          subst h
          simpa [motion] using hx
        · refine ⟨n, 1, ?_⟩
          subst h
          simpa [motion] using hx
        · refine ⟨n, 2, ?_⟩
          subst h
          simpa [motion] using hx
        · refine ⟨n, 3, ?_⟩
          subst h
          simpa [motion] using hx
      · rintro ⟨n, i, hi⟩
        refine ⟨_, hi, ((hf' y _).2 ⟨n, ?_⟩).symm⟩
        fin_cases i <;> simp [motion]
    rw [this]
    refine isOpen_iUnion fun n => isOpen_iUnion fun i => hV.preimage ?_
    fin_cases i <;> (simp only [motion]; simp; fun_prop)
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x =>
    ⟨Metric.ball x (1 / 4), Metric.ball_mem_nhds x (by norm_num), ?_⟩
  refine .of_continuous_injective_isOpenMap (hf.continuous.comp continuous_subtype_val) ?_
    (hopen.comp Metric.isOpen_ball.isOpenMap_subtype_val)
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  by_contra hne
  obtain ⟨i, hi⟩ := rel_discrete a b ((hf' a b).1 hab) fun h => hne (Subtype.ext h.symm)
  have h1 := (dist_le_pi_dist a x i).trans_lt (Metric.mem_ball.1 ha)
  have h2 := (dist_le_pi_dist b x i).trans_lt (Metric.mem_ball.1 hb)
  have h3 := dist_triangle_right (b i) (a i) (x i)
  rw [Real.dist_eq] at h1 h2 h3
  rw [Real.dist_eq, Real.dist_eq] at h3
  linarith

/-- It is a closed connected 3-manifold. -/
theorem closed_threeManifold {X : Type*} [TopologicalSpace X] (h : IsHantzscheWendt X) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) X) ∧ T2Space X ∧ CompactSpace X := by
  obtain ⟨e⟩ := nonempty_homeomorph flat_quotient h
  exact ⟨⟨e.chartedSpace⟩, e.t2Space, e.compactSpace⟩

/-- It is orientable: the smooth manifold that satisfies the definition carries an orientation. -/
theorem orientable :
    Manifold.IsOrientableB (𝓡 3) Manifold.HantzscheWendt ∧
      IsHantzscheWendt Manifold.HantzscheWendt :=
  ⟨⟨Manifold.HantzscheWendt.orientation⟩, flat_quotient⟩

/-- The 3-torus covers it four times: the holonomy has order four. -/
theorem four_sheets {X : Type*} [TopologicalSpace X] {f : (Fin 3 → ℝ) → X}
    (hf' : ∀ x y, f x = f y ↔ hantzscheWendtRel x y) (x : Fin 3 → ℝ) :
    ∀ i j : Fin 4, i ≠ j → ∀ n : Fin 3 → ℤ,
      f (motion 0 i x) = f x ∧ motion 0 i x ≠ motion n j x := by
  intro i j hij n
  refine ⟨((hf' x _).2 ⟨0, ?_⟩).symm, fun h => ?_⟩
  · fin_cases i <;> simp [motion]
  · have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    have key : ∀ m : ℤ, (1 / 2 : ℝ) + m ≠ 0 ∧ (1 / 2 : ℝ) ≠ m := fun m => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h2 : (1 : ℤ) + 2 * m = 0 := by
          exact_mod_cast (show (1 : ℝ) + 2 * m = 0 by linarith)
        omega
      · have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast (show (1 : ℝ) = 2 * m by linarith)
        omega
    obtain ⟨p0, q0⟩ := key (n 0)
    obtain ⟨p1, q1⟩ := key (n 1)
    obtain ⟨p2, q2⟩ := key (n 2)
    fin_cases i <;> fin_cases j <;> simp [motion] at hij e0 e1 e2 <;>
      first
        | exact q0 (by linarith) | exact q1 (by linarith) | exact q2 (by linarith)
        | exact p0 (by linarith) | exact p1 (by linarith) | exact p2 (by linarith)

/-- The half-turn manifold, which fibres over the circle, is not one. -/
theorem not_halfTurn {X : Type*} [TopologicalSpace X] (hX : IsHalfTurnManifold X) :
    ¬IsHantzscheWendt X := fun h => by
  obtain ⟨e⟩ := hX
  let R := Homeomorph.MappingTorus.Rel (Homeomorph.inv (Circle × Circle))
  have hg : ∀ a b, R a b →
      Circle.exp (2 * π * ((a.2 : unitInterval) : ℝ)) = Circle.exp (2 * π * (b.2 : ℝ)) := by
    rintro a b ⟨ha, hb, -⟩
    simp [ha, hb, Circle.exp_two_pi]
  let g : C(Quot R, Circle) :=
    ⟨Quot.lift (fun a => Circle.exp (2 * π * (a.2 : ℝ))) hg, continuous_quot_lift _ (by fun_prop)⟩
  obtain ⟨ψ, hψ⟩ := exists_lift_circle (of_homeomorph e h) g
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun t => ψ (Quot.mk R ((1, 1), t)))
    (G := fun t : unitInterval => 2 * π * (t : ℝ)) (by fun_prop) (by fun_prop)
    fun t => (hψ (Quot.mk R ((1, 1), t))).symm
  have h01 : Quot.mk R (((1 : Circle), (1 : Circle)), (0 : unitInterval)) = Quot.mk R ((1, 1), 1) :=
    Quot.sound ⟨rfl, rfl, by simp⟩
  have h0 := hm 0
  have h1 := hm 1
  rw [h01] at h0
  simp at h0 h1
  linarith [pi_pos]

/-- The manifold is connected, being an image of `ℝ³`. -/
theorem connectedSpace {X : Type*} [TopologicalSpace X] (h : IsHantzscheWendt X) :
    ConnectedSpace X := by
  obtain ⟨f, hf, -⟩ := h
  exact hf.surjective.connectedSpace hf.continuous

/-- A point is not the Hantzsche–Wendt manifold. -/
theorem not_subsingleton (X : Type*) [TopologicalSpace X] [Subsingleton X] :
    ¬IsHantzscheWendt X := fun ⟨_, _, hf⟩ =>
  not_rel_half_period.1 ((hf _ _).1 (Subsingleton.elim _ _))

end

end Manifold3.HantzscheWendtTests
