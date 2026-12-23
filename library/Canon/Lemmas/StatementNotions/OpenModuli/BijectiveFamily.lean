/-
Smooth families of bijections with invertible differentials.
-/
import Canon.Lemmas.Manifold.CornerInverse
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.StableMappingClass.EarleEells.Move

/-!
# Moves from families of bijections

A smooth family of bijections of a manifold, with or without boundary, which are the identity off
one compact set and have injective differentials, is a move: the inverses depend smoothly on the
parameter.

## Main results

* `StatementNotions.OpenModuli.exists_move_of_bijective`.
-/

open Set Filter Topology Function
open StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

omit [FiniteDimensional ℝ E] [ChartedSpace H M] [IsManifold I ∞ M] [FiniteDimensional ℝ Q]
  [NormedSpace ℝ Q] in
/-- A continuous family of self-maps which are the identity off a compact set is closed, as a map
of the product with the parameters. -/
theorem isClosedMap_graph {k : Q × M → M} (hk : Continuous k) {K : Set M} (hK : IsCompact K)
    (hkK : ∀ q, ∀ x ∉ K, k (q, x) = x) : IsClosedMap fun p : Q × M => (p.1, k p) := by
  intro C hC
  have hsplit : (fun p : Q × M => (p.1, k p)) '' C =
      (C ∩ {p | k p = p.2}) ∪ Prod.fst '' {a : (Q × M) × K | (a.1.1, (a.2 : M)) ∈ C ∧
        k (a.1.1, (a.2 : M)) = a.1.2} := by
    ext ⟨q, y⟩
    constructor
    · rintro ⟨⟨q', x⟩, hx, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      by_cases hxK : x ∈ K
      · exact Or.inr ⟨((q', k (q', x)), ⟨x, hxK⟩), ⟨hx, rfl⟩, rfl⟩
      · have h := hkK q' x hxK
        exact Or.inl (by rw [h]; exact ⟨hx, h⟩)
    · rintro (⟨hx, h⟩ | ⟨⟨⟨q', y'⟩, x⟩, ⟨hx, h⟩, e⟩)
      · exact ⟨(q, y), hx, Prod.ext rfl h⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨(q', x), hx, Prod.ext rfl h⟩
  rw [hsplit]
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hc : Continuous fun a : (Q × M) × K => (a.1.1, (a.2 : M)) :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  exact (hC.inter (isClosed_eq hk continuous_snd)).union (isClosedMap_fst_of_compactSpace _
    ((hC.preimage hc).inter (isClosed_eq (hk.comp hc) (continuous_snd.comp continuous_fst))))

/-- **A smooth family of bijections with injective differentials is a move.** -/
theorem exists_move_of_bijective {k : Q × M → M} (hk : ContMDiff (𝓘(ℝ, Q).prod I) I ∞ k)
    {K : Set M} (hK : IsCompact K) (hkK : ∀ q, ∀ x ∉ K, k (q, x) = x)
    (hb : ∀ q, Bijective fun x => k (q, x))
    (hd : ∀ q x, Injective (mfderiv I I (fun y => k (q, y)) x)) :
    ∃ f : Move I Q M, f.toFun = k := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace Q := FiniteDimensional.complete ℝ Q
  have hg : ContMDiff (𝓘(ℝ, Q).prod I) (𝓘(ℝ, Q).prod I) ∞ fun p : Q × M => (p.1, k p) :=
    contMDiff_fst.prodMk hk
  obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_eq_of_isClosedMap hg
    ⟨fun p p' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h1 ((hb p.1).1 (h2.trans (by rw [h1]))),
    fun p => ⟨(p.1, ((hb p.1).2 p.2).choose), Prod.ext rfl ((hb p.1).2 p.2).choose_spec⟩⟩
    (isClosedMap_graph hk.continuous hK hkK)
    (fun p => Manifold.bijective_mfderiv_of_injective
      ((Manifold.injective_mfderiv_iff_of_fst_eq ((hg p).mdifferentiableAt (by simp))
        fun _ => rfl).2 (hd p.1 p.2)))
  have he1 : ∀ p, (e.symm p).1 = p.1 := fun p => by
    have h := congrArg Prod.fst (congrFun he (e.symm p))
    rw [e.apply_symm_apply] at h
    exact h.symm
  refine ⟨⟨k, fun p => (e.symm p).2, hk, contMDiff_snd.comp e.symm.contMDiff, fun q x => ?_,
    fun q x => ?_, K, hK, hkK⟩, rfl⟩
  · have h : e (q, x) = (q, k (q, x)) := congrFun he (q, x)
    rw [← h, e.symm_apply_apply]
  · have h := congrArg Prod.snd (congrFun he (e.symm (q, x)))
    rw [e.apply_symm_apply] at h
    change x = k (e.symm (q, x)) at h
    rw [show (q, (e.symm (q, x)).2) = e.symm (q, x) from Prod.ext (he1 (q, x)).symm rfl]
    exact h.symm

end StatementNotions.OpenModuli
