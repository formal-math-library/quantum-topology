import Canon.Lemmas.Topology.SectionExtension.Manifold
import Canon.Lemmas.Topology.VerticalPath

/-!
# Lifts to a fibration over a manifold with boundary

Let `c : X → F` be a map over `B` of two Serre fibrations that has the compression property for the
cubes of dimension at most `d + 1` on every fibre, and let `M` be a manifold of dimension `d` with
boundary `A`. Then `φ ↦ c ∘ φ` is a bijection from the lifts of a map `M → B` to `X` with given
values on `A`, up to homotopy through lifts relative to `A`, to the lifts to `F` with the image
values on `A`, up to the same relation.

## Main results

* `SectionExtension.exists_lift_homotopy`: surjectivity, also for values that are given on the
  boundary only.
* `SectionExtension.exists_homotopy_of_comp`: injectivity.
-/

open Set Topology DeltaGeneratedQuillen FibrewiseMap

namespace SectionExtension

variable {X F B M : Type*} [TopologicalSpace X] [TopologicalSpace F] [TopologicalSpace B]
  [TopologicalSpace M] {d : ℕ} {A : Set M} {c : C(X, F)} {q : C(F, B)}

/-- **Surjectivity.** A lift `s` to `F` which on the boundary comes from a lift `φ₀` to `X` is
homotopic to one that comes from a lift extending `φ₀`, through lifts and relative to the
boundary. -/
theorem exists_lift_homotopy [T2Space M] [SigmaCompactSpace M] (hA : IsLocallyCube d A)
    (hX : IsSerreFibration (q.comp c)) (hF : IsSerreFibration q)
    (h : ∀ n ≤ d, ∀ b, IsCompressingAt (fibreMap c q b) n) (s : C(M, F)) (φ₀ : C(A, X))
    (hs : ∀ a, c (φ₀ a) = s a) :
    ∃ (φ : C(M, X)) (H : C(M × unitInterval, F)), (∀ a : A, φ a = φ₀ a) ∧
      (∀ x, H (x, 0) = c (φ x)) ∧ (∀ x, H (x, 1) = s x) ∧ (∀ z, q (H z) = q (s z.1)) ∧
        ∀ (a : A) t, H (a, t) = s a := by
  let W := {z : M × VerticalPath c q // s z.1 = verticalEnd c q z.2}
  let π : C(W, M) := ⟨fun z => z.1.1, by fun_prop⟩
  let v : C(W, VerticalPath c q) := ⟨fun z => z.1.2, by fun_prop⟩
  have hπ : ∀ n ≤ d, HasCubeLiftsAt π n := by
    intro n hn f G hf
    obtain ⟨L, hL, hLG⟩ := exists_lift_verticalEnd hX hF (h n hn) (v.comp f) (s.comp G)
      fun b => (congrArg s (hf b)).trans (f b).2
    refine ⟨⟨fun y => ⟨(G y, L y), (DFunLike.congr_fun hLG y).symm⟩, by fun_prop⟩, fun b => ?_, rfl⟩
    exact Subtype.ext (Prod.ext (hf b) (hL b))
  let k : C(F, C(unitInterval, F)) := ⟨ContinuousMap.const _, ContinuousMap.continuous_const'⟩
  obtain ⟨g, hg, hgA⟩ := exists_section hA hπ
    ⟨fun a => ⟨(a, ⟨(φ₀ a, k (c (φ₀ a))), rfl, fun _ => rfl⟩), (hs a).symm⟩,
      (continuous_subtype_val.prodMk ((φ₀.continuous.prodMk (k.continuous.comp
        (c.continuous.comp φ₀.continuous))).subtype_mk _)).subtype_mk _⟩ fun _ => rfl
  have hv : Continuous fun x => (v (g x)).1 := continuous_subtype_val.comp (v.comp g).continuous
  have hgs : ∀ x, (v (g x)).1.2 1 = s x := fun x =>
    ((g x).2.symm).trans (congrArg s (hg x))
  have hq : ∀ x t, q ((v (g x)).1.2 t) = q (s x) := fun x t => by
    rw [← hgs, (v (g x)).2.2, (v (g x)).2.2]
  refine ⟨⟨fun x => (v (g x)).1.1, continuous_fst.comp hv⟩,
    ⟨fun z => (v (g z.1)).1.2 z.2, (continuous_snd.comp (hv.comp continuous_fst)).eval
      continuous_snd⟩, fun a => ?_, fun x => (v (g x)).2.1, hgs, fun z => hq z.1 z.2, fun a t => ?_⟩
  · exact congrArg (fun w : W => (v w).1.1) (hgA a)
  · exact (congrArg (fun w : W => (v w).1.2 t) (hgA a)).trans (hs a)

/-- **Injectivity.** Two lifts to `X` that agree on the boundary are homotopic through lifts and
relative to the boundary if the lifts to `F` that come from them are. -/
theorem exists_homotopy_of_comp [T2Space M] [SigmaCompactSpace M] (hA : IsLocallyCube d A)
    (hX : IsSerreFibration (q.comp c)) (hF : IsSerreFibration q)
    (h : ∀ n ≤ d + 1, ∀ b, IsCompressingAt (fibreMap c q b) n) (φ ψ : C(M, X))
    (H : C(M × unitInterval, F)) (h0 : ∀ x, H (x, 0) = c (φ x)) (h1 : ∀ x, H (x, 1) = c (ψ x))
    (hH : ∀ z, q (H z) = q (c (φ z.1))) (hAH : ∀ a ∈ A, ∀ t, H (a, t) = c (φ a))
    (hφψ : ∀ a ∈ A, φ a = ψ a) :
    ∃ K : C(M × unitInterval, X), (∀ x, K (x, 0) = φ x) ∧ (∀ x, K (x, 1) = ψ x) ∧
      (∀ z, q (c (K z)) = q (c (φ z.1))) ∧ ∀ a ∈ A, ∀ t, K (a, t) = φ a := by
  classical
  let A' : Set (M × unitInterval) := {z | z.1 ∈ A ∨ z.2 = 0 ∨ z.2 = 1}
  let f : M × unitInterval → X := fun z => if z.2 = 1 then ψ z.1 else φ z.1
  have hf1 : ∀ x, f (x, 1) = ψ x := fun x => if_pos rfl
  have hfA : ∀ z : M × unitInterval, z.1 ∈ A ∨ z.2 = 0 → f z = φ z.1 := by
    rintro ⟨x, t⟩ hz
    by_cases ht : t = 1
    · subst ht
      rw [hf1]
      exact (hφψ x (hz.resolve_right one_ne_zero)).symm
    · exact if_neg ht
  have hf : ContinuousOn f A' := by
    have : A' = {z | z.1 ∈ A ∨ z.2 = 0} ∪ {z | z.2 = 1} := by
      ext z
      simp only [A', mem_ofPred_eq, mem_union, or_assoc]
    rw [this]
    refine ContinuousOn.union_of_isClosed ?_ ?_ ((hA.isClosed.preimage continuous_fst).union
      (isClosed_eq continuous_snd continuous_const)) (isClosed_eq continuous_snd continuous_const)
    · exact (φ.continuous.comp continuous_fst).continuousOn.congr fun z hz => hfA z hz
    · exact (ψ.continuous.comp continuous_fst).continuousOn.congr fun z hz => if_pos hz
  have hcf : ∀ z ∈ A', c (f z) = H z := by
    rintro ⟨x, t⟩ hz
    by_cases ht : t = 1
    · subst ht
      rw [hf1, h1]
    · have hz' : x ∈ A ∨ t = 0 := hz.imp_right fun h => h.resolve_right ht
      rw [hfA (x, t) hz']
      rcases hz' with hx | rfl
      · exact (hAH x hx t).symm
      · exact (h0 x).symm
  obtain ⟨K, G, hK, hG0, -, hqG, -⟩ := exists_lift_homotopy hA.prod_unitInterval hX hF h H
    ⟨fun z : A' => f z, hf.comp_continuous continuous_subtype_val fun z => z.2⟩
    fun z => hcf z z.2
  refine ⟨K, fun x => ?_, fun x => ?_, fun z => ?_, fun a ha t => ?_⟩
  · exact (hK ⟨(x, 0), Or.inr (Or.inl rfl)⟩).trans (hfA _ (Or.inr rfl))
  · exact (hK ⟨(x, 1), Or.inr (Or.inr rfl)⟩).trans (hf1 x)
  · rw [← hG0, hqG, hH]
  · exact (hK ⟨(a, t), Or.inl ha⟩).trans (hfA _ (Or.inl ha))

end SectionExtension
