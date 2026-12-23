/-
The degrees of the PBW monomials of the specialised form.
-/
import Canon.Lemmas.QuantumGroup.DCK.DepthGrading
import Canon.Lemmas.QuantumGroup.DCK.PresentedKernel

/-!
# Degrees of the PBW monomials

The monomial `ω(E^a) K_μ E^b` of a longest word has the degree of `b` minus that of `a`.

* `Uq.specPart_le_span_specMonomial`: the homogeneous part of `U_ζ` of degree `γ` is spanned by the
  monomials of degree `γ`.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} {k : Type v} [Field k] {C : CartanDatum I}

/-- The Chevalley involution changes the sign of the degree. -/
theorem chevalleyHom_mem_gradedPart {q : kˣ} {γ : I →₀ ℤ} {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ gradedPart k q (RootDatum.rootLattice C) γ) :
    chevalleyHom k q (RootDatum.rootLattice C) x ∈
      gradedPart k q (RootDatum.rootLattice C) (-γ) := by
  obtain ⟨y, hy, h⟩ := exists_mem_gradedPart_of_generators (-AddMonoidHom.id (I →₀ ℤ))
    (T := chevalleyHom k q (RootDatum.rootLattice C)) (θ := AlgHom.id k _)
    (fun j => ⟨_, F_mem_gradedPart k q _ j, chevalleyHom_E j⟩)
    (fun j => ⟨E k q _ j, by simpa using E_mem_gradedPart k q (RootDatum.rootLattice C) j,
      chevalleyHom_F j⟩)
    (fun μ => ⟨_, K_mem_gradedPart k q _ (-μ), chevalleyHom_K μ⟩) hx
  exact h.symm ▸ hy

variable [Fintype I] [DecidableEq I]

/-- The degree of a monomial. -/
theorem dckMonomial_mem_gradedPart {q : kˣ} (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I) (p) :
    dckMonomial hC hq w p ∈ gradedPart k q (RootDatum.rootLattice C)
      (C.wordWeight w p.2.2 - C.wordWeight w p.1) := by
  have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded
    (chevalleyHom_mem_gradedPart (monoInc_mem_gradedPart hC hq w p.1))
    (K_mem_gradedPart k q (RootDatum.rootLattice C) p.2.1)) (monoInc_mem_gradedPart hC hq w p.2.2)
  rwa [add_zero, neg_add_eq_sub] at h

variable {ζ : kˣ} {w : List I} (hC : C.IsFiniteType) (hg : IsGoodValue C ζ)
  (hw : C.IsLongestWord w)

/-- The reduction of a homogeneous element of the local form. -/
theorem dckLocalMk_mem_span_of_mem_gradedPart {γ : I →₀ ℤ} {y : dckLocalForm k C ζ}
    (hy : (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
      gradedPart (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) γ) :
    dckLocalMk k C ζ y ∈ Submodule.span k (specMonomial hC hg hw ''
      {p | C.wordWeight w p.2.2 - C.wordWeight w p.1 = γ}) := by
  obtain ⟨b, hb⟩ := exists_basis_dckMonomial hC (genericParameter_not_root (k := k)) hw
  obtain ⟨s, hs⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((SetLike.ext_iff.1
    (span_dckMonomial_eq_dckForm hC genericParameter_not_root (isFormRing_regularAt hg) hw) y.1).2
      ((Subalgebra.mem_restrictScalars k).1 y.2))
  have hs' : ∑ p ∈ s.support, (s p : RatFunc k) • b p = y := by
    rw [← hs, hb]
    exact Finset.sum_congr rfl fun p _ => IsScalarTower.algebraMap_smul (RatFunc k) (s p) _
  have hrepr (p) : b.repr y p = s p := by
    rw [← hs', map_sum, Finsupp.finsetSum_apply]
    simp +contextual [Finsupp.single_apply]
  have e : y = ∑ p ∈ s.support, localSMul (s p)
      ⟨_, dckMonomial_mem_dckLocalForm hC hg hw p⟩ := by
    refine Subtype.ext ?_
    rw [← hs', AddSubmonoidClass.coe_finsetSum, hb]
    rfl
  have hmem := mem_span_image_of_mem_gradedPart _ _
    (dckMonomial_mem_gradedPart hC (genericParameter_not_root (k := k)) w) Set.univ
    (by rw [Set.image_univ, ← hb, b.span_eq]; trivial) hy
  rw [← hb, b.mem_span_image] at hmem
  rw [e, map_sum]
  refine sum_mem fun p hp => ?_
  rw [dckLocalMk_localSMul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, (hmem (Finsupp.mem_support_iff.2
    fun h => Finsupp.mem_support_iff.1 hp (Subtype.ext ((hrepr p).symm.trans h)))).2, rfl⟩)

/-- **The part of `U_ζ` of degree `γ`** is spanned by the monomials of degree `γ`. -/
theorem specPart_le_span_specMonomial (γ : I →₀ ℤ) :
    specPart hg γ ≤ Submodule.span k (specMonomial hC hg hw ''
      {p | C.wordWeight w p.2.2 - C.wordWeight w p.1 = γ}) := by
  rw [specPart, gradedPart, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  let f : I ⊕ I ⊕ (I →₀ ℤ) → dckLocalForm k C ζ :=
    Sum.elim (localE C ζ) (Sum.elim (localF C ζ) (localK C ζ))
  have h : specHom hg (l.map (generator k ζ (RootDatum.rootLattice C))).prod =
      dckLocalMk k C ζ (l.map f).prod := by
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
    rcases s with i | i | μ
    exacts [(specHom_E hg i).trans (dckLocalMk_localE i).symm,
      (specHom_F hg i).trans (dckLocalMk_localF i).symm,
      (specHom_K hg μ).trans (dckLocalMk_localK μ).symm]
  refine h ▸ dckLocalMk_mem_span_of_mem_gradedPart hC hg hw (Submodule.subset_span ⟨l, hl, ?_⟩)
  refine (map_list_prod (dckLocalForm k C ζ).val _).trans ?_
  rw [List.map_map]
  refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
  rcases s with i | i | μ <;> rfl

end Uq

end QuantumGroup

end
