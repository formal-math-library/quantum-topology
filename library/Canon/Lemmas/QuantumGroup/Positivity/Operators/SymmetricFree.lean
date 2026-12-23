/-
The polynomials of weight `ν` over the polynomials symmetric at every vertex.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Defs
import Canon.Lemmas.QuantumGroup.Positivity.Operators.DemazureBlock

/-!
# A basis over the polynomials symmetric at every vertex

The polynomial ring `Pol ν` has a finite homogeneous basis over `symmetricPart ν`, with
coordinates given by linear maps, and the generating function of its degrees is the product of
the `1 + q + ⋯ + q ^ j`, `j < ν i`, over the vertices `i`.

## Main results

* `QuantumGroup.PositivityRoute.mem_symmetricPart_iff`
* `QuantumGroup.PositivityRoute.exists_symmetric_basis`
-/

open MvPolynomial

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (ν : I → ℕ)

/-- The variables of a vertex. -/
abbrev vertexBlock (i : I) : Fin (ν i) ↪ Var ν :=
  Function.Embedding.sigmaMk (β := fun i => Fin (ν i)) i

/-- A submonoid of permutations of `Fin n` that contains the exchanges of neighbours is
everything. -/
theorem mem_of_adjacent_swap {n : ℕ} (P : Submonoid (Equiv.Perm (Fin n)))
    (hP : ∀ (a : ℕ) (ha : a + 1 < n), Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ ∈ P)
    (π : Equiv.Perm (Fin n)) : π ∈ P := by
  rcases n with _ | m
  · rw [Subsingleton.elim π 1]; exact P.one_mem
  · have hπ : π ∈ (⊤ : Submonoid (Equiv.Perm (Fin (m + 1)))) := Submonoid.mem_top π
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ m] at hπ
    refine Submonoid.closure_le.2 ?_ hπ
    rintro _ ⟨a, rfl⟩
    exact hP a (by omega)

/-- A polynomial is symmetric at every vertex if it is fixed by the exchanges of neighbouring
levels. -/
theorem mem_symmetricPart_iff (f : Pol ν) :
    f ∈ symmetricPart ν ↔ ∀ i, IsBlockSymmetric (vertexBlock ν i) f := by
  have hswap : ∀ (i : I) (a b : Fin (ν i)),
      (fun v : Var ν => (⟨v.1, (Pi.mulSingle (M := fun i => Equiv.Perm (Fin (ν i))) i
        (Equiv.swap a b)) v.1 v.2⟩ : Var ν)) =
        Equiv.swap (vertexBlock ν i a) (vertexBlock ν i b) := by
    intro i a b
    funext ⟨j, c⟩
    by_cases hj : j = i
    · subst hj
      rw [Pi.mulSingle_eq_same]
      exact
        ((Function.Embedding.sigmaMk (β := fun i => Fin (ν i)) j).injective.swap_apply a b c).symm
    · rw [Pi.mulSingle_eq_of_ne hj, Equiv.swap_apply_of_ne_of_ne]
      · rfl
      all_goals exact fun h => hj (congrArg Sigma.fst h :)
  constructor
  · intro hf i a ha
    have := hf (Pi.mulSingle i (Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩))
    rwa [hswap] at this
  · intro hf
    let F : Submonoid (∀ i, Equiv.Perm (Fin (ν i))) :=
      { carrier := {σ | rename (fun v : Var ν => (⟨v.1, σ v.1 v.2⟩ : Var ν)) f = f}
        one_mem' := rename_id_apply f
        mul_mem' := fun {σ τ} hσ hτ => by
          change rename _ f = f
          conv_rhs => rw [← hσ, ← hτ, rename_rename]
          rfl }
    suffices ∀ σ, σ ∈ F from fun σ => this σ
    have h1 : ∀ (i : I) (π : Equiv.Perm (Fin (ν i))), Pi.mulSingle i π ∈ F := by
      intro i π
      exact mem_of_adjacent_swap (F.comap (MonoidHom.mulSingle (fun i => Equiv.Perm (Fin (ν i))) i))
        (fun a ha => by
          change rename _ f = f
          rw [MonoidHom.mulSingle_apply, hswap]
          exact hf i a ha) π
    intro σ
    suffices ∀ (s : Finset I) (σ : ∀ i, Equiv.Perm (Fin (ν i))),
        (∀ i, i ∉ s → σ i = 1) → σ ∈ F from this Finset.univ σ (by simp)
    intro s
    induction s using Finset.induction with
    | empty => intro σ hσ; rw [show σ = 1 from funext fun i => hσ i (by simp)]; exact F.one_mem
    | insert i s _ ih =>
      intro σ hσ
      rw [show σ = Pi.mulSingle i (σ i) * Function.update σ i 1 from funext fun j => by
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.mulSingle_eq_of_ne hj, Function.update_of_ne hj]]
      refine F.mul_mem (h1 i _) (ih _ fun j hj => ?_)
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]; exact hσ j (by simp [hji, hj])

omit [Fintype I] in
/-- A homogeneous basis of polynomials over those symmetric at the vertices of a finite set,
compatible with exchanges at the other vertices. -/
theorem exists_partial_basis (s : Finset I) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (U : ι → Pol ν) (e : ι → ℕ)
      (c : ι → Module.End ℝ (Pol ν)),
      (∀ f, ∑ j, U j * c j f = f) ∧
      (∀ i j, c i (U j) = if i = j then 1 else 0) ∧
      (∀ j f, ∀ v ∈ s, IsBlockSymmetric (vertexBlock ν v) (c j f)) ∧
      (∀ j p f, (∀ v ∈ s, IsBlockSymmetric (vertexBlock ν v) p) → c j (p * f) = p * c j f) ∧
      (∀ j, ∀ v, v ∉ s → ∀ a b : Fin (ν v),
        rename (Equiv.swap (vertexBlock ν v a) (vertexBlock ν v b)) (U j) = U j ∧
        ∀ f, c j (rename (Equiv.swap (vertexBlock ν v a) (vertexBlock ν v b)) f) =
          rename (Equiv.swap (vertexBlock ν v a) (vertexBlock ν v b)) (c j f)) ∧
      (∀ j, IsWeightedHomogeneous (1 : Var ν → ℤ) (U j) (e j)) ∧
      (∀ j f m, IsWeightedHomogeneous (1 : Var ν → ℤ) f m →
        IsWeightedHomogeneous (1 : Var ν → ℤ) (c j f) (m - e j)) ∧
      ∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j =
          ∏ v ∈ s, ∏ j ∈ Finset.range (ν v), ∑ t ∈ Finset.range (j + 1), q ^ t := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨Unit, inferInstance, inferInstance, fun _ => 1, fun _ => 0, fun _ => 1,
      fun f => by simp, fun i j => by simp, fun _ _ v hv => absurd hv (Finset.notMem_empty v),
      fun _ _ _ _ => rfl, fun _ _ _ _ _ => ⟨map_one _, fun _ => rfl⟩,
      fun _ => isWeightedHomogeneous_one ℝ _, fun _ f m hf => by simpa using hf,
      fun S _ q => by simp⟩
  | insert v s hv ih =>
    obtain ⟨ι, _, _, U, e, c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    obtain ⟨κ, _, _, U', e', c', k1, k2, k3, k4, k5, k6, k7, k8⟩ :=
      exists_block_basis (k := ℝ) (vertexBlock ν v)
    have hout : ∀ (w : I), w ≠ v → ∀ a : Fin (ν w), ∀ b, vertexBlock ν v b ≠ vertexBlock ν w a :=
      fun w hw a b h => hw (congrArg Sigma.fst h : v = w).symm
    have hUsym : ∀ j, IsBlockSymmetric (vertexBlock ν v) (U j) :=
      fun j a ha => (h5 j v hv _ _).1
    have hU'sym : ∀ j, ∀ w ∈ s, IsBlockSymmetric (vertexBlock ν w) (U' j) := fun j w hw a ha =>
      (k5 j _ _ (hout w (fun e => hv (e ▸ hw)) _) (hout w (fun e => hv (e ▸ hw)) _)).1
    refine ⟨ι × κ, inferInstance, inferInstance, fun p => U p.1 * U' p.2,
      fun p => e p.1 + e' p.2, fun p => c p.1 * c' p.2, fun f => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Fintype.sum_prod_type, Module.End.mul_apply]
      rw [Finset.sum_comm]
      conv_rhs => rw [← k1 f]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [← h1 (c' j f), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rintro ⟨i, j⟩ ⟨i', j'⟩
      simp only [Module.End.mul_apply, Prod.mk.injEq]
      rw [k4 j _ _ (hUsym i'), k2 j j', mul_ite, mul_one, mul_zero, apply_ite (c i), map_zero,
        h2 i i']
      split_ifs <;> first | rfl | (exfalso; tauto)
    · rintro ⟨i, j⟩ f w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · intro a ha
        rw [Module.End.mul_apply, ← (h5 i _ hv _ _).2, k3 j f a ha]
      · exact h3 i _ w hw
    · rintro ⟨i, j⟩ p f hp
      simp only [Module.End.mul_apply]
      rw [k4 j p f (hp v (Finset.mem_insert_self v s)),
        h4 i p _ fun w hw => hp w (Finset.mem_insert_of_mem hw)]
    · rintro ⟨i, j⟩ w hw a b
      rw [Finset.mem_insert, not_or] at hw
      have hk := k5 j _ _ (hout w hw.1 a) (hout w hw.1 b)
      refine ⟨by rw [map_mul, (h5 i w hw.2 a b).1, hk.1], fun f => ?_⟩
      simp only [Module.End.mul_apply]
      rw [hk.2, (h5 i w hw.2 a b).2]
    · rintro ⟨i, j⟩
      simpa using (h6 i).mul (k6 j)
    · rintro ⟨i, j⟩ f m hf
      have := h7 i _ _ (k7 j f m hf)
      rw [Module.End.mul_apply]
      convert this using 1
      push_cast; ring
    · intro S _ q
      rw [Finset.prod_insert hv, ← k8 S q, ← h8 S q, Fintype.sum_prod_type, Finset.sum_comm,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_add, mul_comm]

/-- The polynomials of weight `ν` have a finite homogeneous basis over those symmetric at every
vertex, with linear coordinates. -/
theorem exists_symmetric_basis :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (U : ι → Pol ν) (e : ι → ℕ)
      (c : ι → Module.End ℝ (Pol ν)),
      (∀ f, ∑ j, U j * c j f = f) ∧
      (∀ i j, c i (U j) = if i = j then 1 else 0) ∧
      (∀ j f, c j f ∈ symmetricPart ν) ∧
      (∀ j, ∀ p ∈ symmetricPart ν, ∀ f, c j (p * f) = p * c j f) ∧
      (∀ j, IsWeightedHomogeneous (1 : Var ν → ℤ) (U j) (e j)) ∧
      (∀ j f m, IsWeightedHomogeneous (1 : Var ν → ℤ) f m →
        IsWeightedHomogeneous (1 : Var ν → ℤ) (c j f) (m - e j)) ∧
      ∀ (S : Type) [CommSemiring S] (q : S),
        ∑ j, q ^ e j = ∏ v, ∏ j ∈ Finset.range (ν v), ∑ t ∈ Finset.range (j + 1), q ^ t := by
  obtain ⟨ι, hι, hι', U, e, c, h1, h2, h3, h4, -, h6, h7, h8⟩ :=
    exists_partial_basis ν Finset.univ
  exact ⟨ι, hι, hι', U, e, c, h1, h2,
    fun j f => (mem_symmetricPart_iff ν _).2 fun v => h3 j f v (Finset.mem_univ v),
    fun j p hp f => h4 j p f fun v _ => (mem_symmetricPart_iff ν p).1 hp v, h6, h7, h8⟩

end PositivityRoute

end QuantumGroup
