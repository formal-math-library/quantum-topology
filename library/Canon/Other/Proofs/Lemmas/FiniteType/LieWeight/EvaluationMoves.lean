import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Invariance
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.Evaluation

/-!
# Evaluations of Jacobi diagrams under isomorphisms, AS and IHX
-/

namespace Canon.FiniteType

open Module

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] {g : LieSuperalgebra K L}
  {B : LinearMap.BilinForm K L}

/-- Forms at the univalent vertices which correspond under the renumbering `π`: for homogeneous
arguments of even total parity they differ by the Koszul sign of the renumbering. -/
def IsRenumberedForm (g : LieSuperalgebra K L) {k k' : ℕ}
    (π : Fin k ≃ Fin k') (Ψ : MultilinearMap K (fun _ : Fin k => L) K)
    (Ψ' : MultilinearMap K (fun _ : Fin k' => L) K) : Prop :=
  ∀ (x : Fin k → L) (t : Fin k → ZMod 2), (∀ q, x q ∈ g.part (t q)) → ∑ q, t q = 0 →
    Ψ' (x ∘ π.symm) = orderSign K (id : Fin k → Fin k) π t * Ψ x

namespace JacobiDiagram

variable [FiniteDimensional K L] {X : Skeleton} {C : Type*} {D D' : JacobiDiagram X C}
  {I : Type*} [Fintype I] [DecidableEq I] {b : Basis I K L} {p : I → ZMod 2}

theorem exists_ranking (D : JacobiDiagram X C) :
    ∃ Q : D.Ends → ℕ, IsAdjacentRanking D.mate Q :=
  exists_isAdjacentRanking _ D.mate_involutive

theorem isChordWord_row (D : JacobiDiagram X C) {k : ℕ}
    (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs) :
    IsChordWord fun x => s(x, (D.rowEquiv o).symm (D.mate (D.rowEquiv o x))) := by
  intro x
  refine ⟨(D.rowEquiv o).symm (D.mate (D.rowEquiv o x)),
    ⟨fun e => D.mate_ne _ ((D.rowEquiv o).symm_apply_eq.1 e), ?_⟩, ?_⟩
  · simp
  · rintro y ⟨hyx, hy⟩
    simp only [Sym2.eq_iff] at hy
    exact (hy.resolve_left fun h => hyx h.1).1

/-- Isomorphic diagrams have the same value when the forms at their univalent vertices
correspond. -/
theorem lieValue_eq_of_iso (hB : g.IsMetric B) (e : D.Iso D') {k k' : ℕ}
    (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs)
    (o' : Fin k' ≃ (Σ x, Fin (D'.numPoints x)) ⊕ Fin D'.numLegs) (π : Fin k ≃ Fin k')
    (hπ : ∀ q, e.endMap (.inr (o q)) = .inr (o' (π q)))
    {Ψ : MultilinearMap K (fun _ : Fin k => L) K} {Ψ' : MultilinearMap K (fun _ : Fin k' => L) K}
    (hΨ : IsRenumberedForm g π Ψ Ψ') : D'.lieValue g B o' Ψ' = D.lieValue g B o Ψ := by
  set b := g.toSuperGrading.homogeneousBasis
  set p := g.toSuperGrading.homogeneousParity
  have hb : IsHomogeneousBasis g.toSuperGrading b p :=
    g.toSuperGrading.isHomogeneousBasis_homogeneousBasis
  let E : D.Ends ≃ D'.Ends := Equiv.ofBijective _ e.endMap_bijective
  have hE : ∀ a, E (D.mate a) = D'.mate (E a) := e.mate_comm
  have hr : ∀ w j, E (vertexEnd w j) = vertexEnd (e.vertexEquiv w) (j + e.rotation w) :=
    fun _ _ => rfl
  refine contractInBasis_congr_pairing hb hB.nondegenerate hB.even hB.supersymm D.mate_involutive
    D.mate_ne (D.rowEquiv o) (fun x y => ?_) ((D'.rowEquiv o').trans E.symm) (fun x y => ?_) _ _
    fun i hi => ?_
  · simp only [Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact .inl h
      · exact .inr ((D.rowEquiv o).symm_apply_eq.1 h)
    · rintro (rfl | h)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨by rw [← h, mate_mate, Equiv.symm_apply_apply],
          by rw [h, Equiv.symm_apply_apply]⟩
  · simp only [Sym2.eq_iff, Equiv.trans_apply, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact .inl h
      · refine .inr (E.eq_symm_apply.2 ?_)
        rw [hE, E.apply_symm_apply, (D'.rowEquiv o').symm_apply_eq.1 h]
    · rintro (rfl | h)
      · exact .inl ⟨rfl, rfl⟩
      · rw [E.eq_symm_apply, hE, E.apply_symm_apply] at h
        exact .inr ⟨by rw [← h, mate_mate, Equiv.symm_apply_apply],
          by rw [h, Equiv.symm_apply_apply]⟩
  · change blockForm _ _ Ψ' (b ∘ (i ∘ E.symm) ∘ D'.rowEquiv o') = _
    rw [D'.blockForm_rowEquiv o' b Ψ', D.blockForm_rowEquiv o b Ψ]
    by_cases hv : ∃ w, ∑ j, p (i (vertexEnd w j)) ≠ 0
    · obtain ⟨w, hw⟩ := hv
      rw [D.labelForm_eq_zero o hb hB Ψ hw, D'.labelForm_eq_zero o' hb hB Ψ'
        (w := e.vertexEquiv w), mul_zero]
      rw [← Equiv.sum_comp (Equiv.addRight (e.rotation w))]
      simpa [← hr] using hw
    simp only [ne_eq, not_exists, not_not] at hv
    let bl : D.Ends → Option (Fin D.numVertices) := Sum.elim (fun q => some q.1) fun _ => none
    have hP : ∀ w j, D.rowRank o (vertexEnd w j) = 3 * w + j := D.rowRank_vertexEnd o
    have hP' : ∀ w j, D'.rowRank o' (E (vertexEnd w j)) =
        3 * (e.vertexEquiv w : ℕ) + (j + e.rotation w : Fin 3) := fun w j => by
      rw [hr, D'.rowRank_vertexEnd o']
    have hin : ∀ z, ∃ q : Fin k, z = o q ∧ D.rowRank o (.inr z) = D.numVertices * 3 + q ∧
        D'.rowRank o' (E (.inr z)) = D'.numVertices * 3 + π q := fun z => ⟨o.symm z, by simp,
      by rw [← D.rowRank_outer o (o.symm z), o.apply_symm_apply], by
        rw [← D'.rowRank_outer o' (π (o.symm z)), ← hπ, o.apply_symm_apply]; rfl⟩
    have hperm : orderSign K ((D.rowEquiv o).symm) ((D'.rowEquiv o').trans E.symm).symm (p ∘ i) =
        (∏ w, orderSign K (id : Fin 3 → Fin 3) (fun j => j + e.rotation w)
          fun j => p (i (vertexEnd w j))) *
        orderSign K (id : Fin k → Fin k) π fun q => p (i (.inr (o q))) := by
      rw [orderSign_congr (π := ⇑(D.rowEquiv o).symm)
        (π' := ⇑((D'.rowEquiv o').trans E.symm).symm) (π₁ := D.rowRank o)
        (π₁' := D'.rowRank o' ∘ E) (fun _ _ => Fin.lt_def) (fun _ _ => Fin.lt_def),
        orderSign_blocks bl (fun c => c.elim D.numVertices fun w => (w : ℕ))
          (fun c => c.elim D'.numVertices fun w => (e.vertexEquiv w : ℕ)) ?_ ?_,
        orderSign_eq_one_of_blocks none, one_mul, Fintype.prod_option, mul_comm]
      · congr 1
        · refine Finset.prod_congr rfl fun w _ => ?_
          rw [prod_fiber_eq_orderSign bl (some w) (fun j => vertexEnd w j)
            (fun j j' h => congrArg Prod.snd (Sum.inl_injective h))]
          · refine orderSign_congr (fun j j' => ?_) (fun j j' => ?_) _
            · simp only [Function.comp_apply, hP, id_eq, Fin.lt_def]
              omega
            · simp only [Function.comp_apply, hP', Fin.lt_def]
              omega
          · rintro (⟨w', j⟩ | z)
            · simp only [bl, Sum.elim_inl, Option.some_inj, Sum.inl.injEq, Prod.mk.injEq]
              exact ⟨fun h => ⟨j, h.symm, rfl⟩, fun ⟨_, h, _⟩ => h.symm⟩
            · simp [bl]
        · rw [prod_fiber_eq_orderSign bl none (fun q => .inr (o q))
            (Sum.inr_injective.comp o.injective)]
          · refine orderSign_congr (fun q q' => ?_) (fun q q' => ?_) _
            · simp only [Function.comp_apply, D.rowRank_outer, id_eq, Fin.lt_def]
              omega
            · have he : ∀ q, D'.rowRank o' (E (.inr (o q))) =
                  D'.numVertices * 3 + π q := fun q => by
                rw [show E (.inr (o q)) = e.endMap (.inr (o q)) from rfl, hπ, D'.rowRank_outer]
              simp only [Function.comp_apply, he, Fin.lt_def]
              omega
          · rintro (⟨w', j⟩ | z)
            · simp [bl]
            · simpa [bl] using ⟨o.symm z, o.apply_symm_apply z⟩
      · rintro (_ | w) hne
        · exact absurd rfl hne
        · refine Eq.trans ?_ (hv w)
          refine Finset.sum_nbij' (fun a => a.elim Prod.snd fun _ => 0)
            (fun j => vertexEnd w j) (fun _ _ => Finset.mem_univ _) (fun j _ => by simp [bl]) ?_
            (fun _ _ => rfl) ?_
          · rintro (⟨w', j⟩ | z) ha <;> simp [bl] at ha
            simp [ha]
          · rintro (⟨w', j⟩ | z) ha <;> simp [bl] at ha
            simp [ha]
      · rintro (⟨w, j⟩ | z) (⟨w', j'⟩ | z') hne
        · have hw : (w : ℕ) ≠ w' := fun h => hne (by simp [bl, Fin.ext h])
          simp only [bl, Sum.elim_inl, Option.elim, hP]
          omega
        · obtain ⟨q, -, hq, -⟩ := hin z'
          simp only [bl, Sum.elim_inl, Sum.elim_inr, Option.elim, hP, hq]
          omega
        · obtain ⟨q, -, hq, -⟩ := hin z
          simp only [bl, Sum.elim_inl, Sum.elim_inr, Option.elim, hP, hq]
          omega
        · exact absurd rfl hne
      · rintro (⟨w, j⟩ | z) (⟨w', j'⟩ | z') hne
        · have hw : (e.vertexEquiv w : ℕ) ≠ e.vertexEquiv w' := fun h =>
            hne (by simp [bl, e.vertexEquiv.injective (Fin.ext h)])
          simp only [bl, Sum.elim_inl, Option.elim, Function.comp_apply, hP']
          omega
        · obtain ⟨q, -, -, hq⟩ := hin z'
          simp only [bl, Sum.elim_inl, Sum.elim_inr, Option.elim, Function.comp_apply, hP', hq]
          omega
        · obtain ⟨q, -, -, hq⟩ := hin z
          simp only [bl, Sum.elim_inl, Sum.elim_inr, Option.elim, Function.comp_apply, hP', hq]
          omega
        · exact absurd rfl hne
    rw [hperm, labelForm, labelForm, ← e.vertexEquiv.prod_comp]
    have hf : ∀ w, (g.vertexForm B fun j => b ((i ∘ E.symm) (vertexEnd (e.vertexEquiv w) j))) =
        orderSign K (id : Fin 3 → Fin 3) (fun j => j + e.rotation w)
            (fun j => p (i (vertexEnd w j))) *
          g.vertexForm B fun j => b (i (vertexEnd w j)) := fun w => by
      rw [← hB.vertexForm_rotate (fun j => hb (i (vertexEnd w j))) (e.rotation w)]
      refine congrArg _ (funext fun j => ?_)
      rw [Function.comp_apply, show E.symm (vertexEnd (e.vertexEquiv w) j) =
        vertexEnd w (j - e.rotation w) from E.symm_apply_eq.2 (by rw [hr, sub_add_cancel])]
    have hx : (fun q => b ((i ∘ E.symm) (.inr (o' q)))) =
        (fun q => b (i (.inr (o q)))) ∘ π.symm := funext fun q => by
      rw [Function.comp_apply, Function.comp_apply, show E.symm (.inr (o' q)) =
        .inr (o (π.symm q)) from E.symm_apply_eq.2 (by
          rw [show E (.inr (o (π.symm q))) = e.endMap (.inr (o (π.symm q))) from rfl, hπ,
            Equiv.apply_symm_apply])]
    simp only [hf, Finset.prod_mul_distrib, hx]
    rw [hΨ _ _ (fun q => hb (i (.inr (o q)))) (D.sum_outer_eq_zero o (s := p ∘ i) hi hv)]
    ring

/-- Reversing the cyclic order at a vertex negates the value. -/
theorem lieValue_add_flipVertex (hB : g.IsMetric B) (D : JacobiDiagram X C)
    (w : Fin D.numVertices) {k : ℕ} (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) :
    D.lieValue g B o Ψ + (D.flipVertex w).lieValue g B o Ψ = 0 := by
  set b := g.toSuperGrading.homogeneousBasis
  set p := g.toSuperGrading.homogeneousParity
  have hb : IsHomogeneousBasis g.toSuperGrading b p :=
    g.toSuperGrading.isHomogeneousBasis_homogeneousBasis
  obtain ⟨Q, hQ⟩ := D.exists_ranking
  let s : Equiv.Perm D.Ends := Equiv.swap (vertexEnd w 1) (vertexEnd w 2)
  rw [show (D.flipVertex w).lieValue g B o Ψ = (D.rewire s).lieValue g B o Ψ from rfl,
    D.lieValue_rewire o hb hB s hQ, D.lieValue_eq_sum o hb hB hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← mul_add]
  refine mul_eq_zero_of_right _ ?_
  have h₁ := D.rowRank_vertexEnd o w 1
  have h₂ := D.rowRank_vertexEnd o w 2
  rw [orderSign_swap (by rw [h₁, h₂]; simp) fun z => by rw [h₁, h₂]; simp; omega]
  simp only [labelForm, s, Equiv.symm_swap, Function.comp_apply]
  have houter : ∀ q, Equiv.swap (vertexEnd w 1 : D.Ends) (vertexEnd w 2) (.inr (o q)) =
      .inr (o q) := fun q => Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl
  simp only [houter]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  rw [Finset.prod_congr rfl (g := fun v => g.vertexForm B fun j => b (i (vertexEnd v j)))
    (f := fun v => g.vertexForm B fun j => b (i (Equiv.swap _ _ (vertexEnd v j)))) fun v hv => by
      have hne := Finset.ne_of_mem_erase hv
      simp [Equiv.swap_apply_def, hne]]
  have hw : (fun j => b (i (Equiv.swap (vertexEnd w 1 : D.Ends) (vertexEnd w 2) (vertexEnd w j)))) =
      ![b (i (vertexEnd w 0)), b (i (vertexEnd w 2)), b (i (vertexEnd w 1))] := by
    funext j; fin_cases j <;> simp [Equiv.swap_apply_def]
  have hw' : ![b (i (vertexEnd w 0)), b (i (vertexEnd w 1)), b (i (vertexEnd w 2))] =
      fun j => b (i (vertexEnd w j)) := by
    funext j; fin_cases j <;> rfl
  rw [hw, hB.vertexForm_swap _ (hb _) (hb _), hw']
  linear_combination (-(g.vertexForm B (fun j => b (i (vertexEnd w j))) *
    (∏ v ∈ Finset.univ.erase w, g.vertexForm B fun j => b (i (vertexEnd v j))) *
    Ψ fun q => b (i (.inr (o q))))) *
    koszulSign_mul_self (R := K) (p (i (vertexEnd w 1))) (p (i (vertexEnd w 2)))

end JacobiDiagram

end Canon.FiniteType
