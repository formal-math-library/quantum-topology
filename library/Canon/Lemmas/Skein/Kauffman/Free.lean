/-
The Kauffman skein module of the 3-sphere: reduction of Kauffman's theorem to two geometric facts.
-/
import Canon.Lemmas.Skein.Kauffman.Basic

/-!
# Reduction of Kauffman's theorem on the skein module of the 3-sphere

The algebraic part of the proof: if a Kauffman polynomial of framed links exists which is
multiplied by `(a + a⁻¹) x⁻¹ - 1` when a trivial component is added to a nonempty link, and if
the class of the empty link spans the module of the skein and framing relations modulo the relations
removing a trivial component, then this quotient is free of rank one on the class of the empty link
and the class of a nonempty link is its Kauffman polynomial times the class of the trivial knot.
-/

open scoped Manifold ContDiff

namespace Skein

namespace KauffmanLinkModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

open Classical in
/-- **The algebraic half of Kauffman's theorem.**  Let `F` be a Kauffman polynomial of framed
links of `M` which is multiplied by `(a + a⁻¹) x⁻¹ - 1` when a trivial framed knot is added to a
nonempty link, and suppose that modulo the relations removing a trivial component every class is
a multiple of the class of the empty link.  Then the quotient is free of rank one on the class of
the empty link, the class of a trivial framed knot is `(a + a⁻¹ - x) x⁻¹` times it, and the
class of a nonempty framed link `L` is `F L` times the class of a trivial framed knot. -/
theorem free_of_isKauffmanPolynomial [T2Space M] [IsManifold I ∞ M] (o : Manifold.Orientation I M)
    {R : Type*} [CommRing R]
    (a x : Rˣ) (F : FramedLink I M → R) (hF : IsKauffmanPolynomial o a x F)
    (hFtriv : ∀ L L' : FramedLink I M, L ≠ ∅ → IsTrivialUnion o L L' →
      F L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * F L)
    (hspan : ∀ L : FramedLink I M,
      (trivialComponentRelations o R a x).mkQ (mk o R a x L) ∈
        Submodule.span R {(trivialComponentRelations o R a x).mkQ (mk o R a x ∅)}) :
    (∃ b : Module.Basis (Fin 1) R
        (KauffmanLinkModule o R a x ⧸ trivialComponentRelations o R a x),
      b 0 = Submodule.Quotient.mk (mk o R a x ∅)) ∧
    (∀ T : FramedLink I M, IsTrivialKnot o T →
      (Submodule.Quotient.mk (mk o R a x T) :
          KauffmanLinkModule o R a x ⧸ trivialComponentRelations o R a x) =
        (((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) * ((x⁻¹ : Rˣ) : R)) •
          Submodule.Quotient.mk (mk o R a x ∅)) ∧
    ∀ L T : FramedLink I M, L ≠ ∅ → IsTrivialKnot o T →
      (Submodule.Quotient.mk (mk o R a x L) :
          KauffmanLinkModule o R a x ⧸ trivialComponentRelations o R a x) =
        F L • Submodule.Quotient.mk (mk o R a x T) := by
  obtain ⟨hiso, hknot, htwist, hquad⟩ := hF
  set δ : R := ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1 with hδ
  set e : KauffmanLinkModule o R a x ⧸ trivialComponentRelations o R a x :=
    (trivialComponentRelations o R a x).mkQ (mk o R a x ∅) with he
  -- the functional with value `1` on the empty link and `δ * F L` on a nonempty link `L`
  obtain ⟨Ψ, hΨ, -⟩ := existsUnique_linearMap_mkQ o R a x
    (fun L : FramedLink I M => if L = ∅ then (1 : R) else δ * F L)
    (fun L L' h => by simp only [h.eq_empty_iff, hiso L L' h])
    (fun Lp Lm L0 Li h => by
      obtain ⟨hp, hm, h0, hi⟩ := h.coe_nonempty
      simp only [if_neg (FramedLink.ne_empty_of_coe_nonempty hp),
        if_neg (FramedLink.ne_empty_of_coe_nonempty hm),
        if_neg (FramedLink.ne_empty_of_coe_nonempty h0),
        if_neg (FramedLink.ne_empty_of_coe_nonempty hi), smul_eq_mul]
      rw [← mul_add, hquad Lp Lm L0 Li h]
      ring)
    (fun L L' h => by
      simp only [if_neg (FramedLink.ne_empty_of_coe_nonempty h.coe_nonempty.1),
        if_neg (FramedLink.ne_empty_of_coe_nonempty h.coe_nonempty.2), smul_eq_mul]
      rw [htwist L L' h]
      ring)
    (fun L L' h => by
      have hL' : L' ≠ ∅ := FramedLink.ne_empty_of_coe_nonempty h.nonempty
      by_cases hL : L = ∅
      · subst hL
        simp only [if_neg hL', if_true, smul_eq_mul, mul_one]
        rw [hknot L' (isTrivialUnion_empty_iff.mp h), mul_one]
      · simp only [if_neg hL', if_neg hL, smul_eq_mul]
        rw [hFtriv L L' hL h])
  have hΨe : Ψ e = 1 := by
    rw [he, hΨ ∅, if_pos rfl]
  -- every element of the quotient is a multiple of the class of the empty link
  have hall : ∀ q : KauffmanLinkModule o R a x ⧸ trivialComponentRelations o R a x,
      q = Ψ q • e := by
    have key : ∀ q : KauffmanLinkModule o R a x ⧸ trivialComponentRelations o R a x,
        q ∈ Submodule.span R {e} := by
      intro q
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (trivialComponentRelations o R a x) q
      have hv : v ∈ Submodule.span R (Set.range (mk o R a x)) := by
        rw [span_range_mk_eq_top]
        exact Submodule.mem_top
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨L, rfl⟩ := hv
        exact hspan L
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add v w _ _ hv hw =>
        rw [map_add]
        exact Submodule.add_mem _ hv hw
      | smul c v _ hv =>
        rw [map_smul]
        exact Submodule.smul_mem _ _ hv
    intro q
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (key q)
    rw [map_smul, hΨe, smul_eq_mul, mul_one]
  have hδ' : ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) * ((x⁻¹ : Rˣ) : R) = δ := by
    rw [hδ, sub_mul, Units.mul_inv]
  refine ⟨?_, fun T hT => mkQ_mk_eq_of_isTrivialKnot o R a x hT, fun L T hL hT => ?_⟩
  · -- the basis
    let Ψe : (KauffmanLinkModule o R a x ⧸ trivialComponentRelations o R a x) ≃ₗ[R] R :=
      LinearEquiv.ofLinearMap Ψ (LinearMap.toSpanSingleton R _ e)
        (by
          apply LinearMap.ext_ring
          simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, hΨe,
            LinearMap.id_apply])
        (by
          ext q
          simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.id_apply]
          exact (hall _).symm)
    refine ⟨Module.Basis.ofEquivFun (Ψe.trans (LinearEquiv.funUnique (Fin 1) R R).symm), ?_⟩
    rw [Module.Basis.coe_ofEquivFun]
    show Ψe.symm ((LinearEquiv.funUnique (Fin 1) R R) (Pi.single 0 1)) = e
    have h1 : (LinearEquiv.funUnique (Fin 1) R R) (Pi.single 0 1) = 1 := by
      simp
    rw [h1]
    show (1 : R) • e = e
    rw [one_smul]
  · have h1 := hall ((trivialComponentRelations o R a x).mkQ (mk o R a x L))
    rw [hΨ L, if_neg hL] at h1
    have h2 := mkQ_mk_eq_of_isTrivialKnot o R a x hT
    rw [hδ'] at h2
    show (trivialComponentRelations o R a x).mkQ (mk o R a x L) =
      F L • (trivialComponentRelations o R a x).mkQ (mk o R a x T)
    rw [h1, h2, smul_smul, mul_comm]

end KauffmanLinkModule

end Skein
