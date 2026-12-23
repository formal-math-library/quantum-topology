import Canon.Lemmas.WebsterWilliamson.GaloisDescent.EssentialImage
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.FrobeniusAcyclic

/-!
# Inverse images of torsion sheaves are acyclic for the Frobenius automorphism

Let `k` be a finite field with algebraic closure `F`. If a power of the Frobenius automorphism fixes
each section of a Weil sheaf and a number kills the sections of each level, then the Weil sheaf is
acyclic for the Frobenius automorphism: the sum over enough conjugates of a section vanishes.

## Main result

* `WebsterWilliamson.QuotientStack.isFrobeniusAcyclic_toWeilSheaf`
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

open LisseEtale invariants Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- A number that kills a sheaf over `k` kills the sections of its inverse image. -/
theorem smul_toWeilSheaf_eq_zero {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)}
    {N : ℕ} {P : Chart S F} (hN : N • 𝟙 (K.obj (op P.level)) = 0)
    (s : ((toWeilSheaf S F R).obj K).obj.obj (op P)) : N • s = 0 := by
  obtain ⟨T, hT, h⟩ := exists_pull_unit_eq s
  obtain ⟨ι, _, Q, f, hf, hf', hcov⟩ := exists_finite_etale_cover hT
  refine section_ext _ (generate_ofArrows_mem hf' hcov) ?_
  rintro _ _ ⟨_, u, _, ⟨a⟩, rfl⟩
  obtain ⟨M, t, ht⟩ := h (Q a) (f a) (hf a)
  have ht' : N • t = 0 := by
    rw [← (hf' a).level_eq] at hN
    exact congr((($hN).hom.app _) t)
  rw [op_comp, Functor.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply, map_nsmul, ← ht,
    ← map_nsmul, ← map_nsmul, ht', map_zero, map_zero, map_zero, map_zero, map_zero]

variable [IsAlgClosed F]

/-- A Weil sheaf is acyclic for the Frobenius automorphism, if a power of the Frobenius automorphism
fixes each section and a number kills the sections of each level. -/
theorem isFrobeniusAcyclic_of_periodic {V : WeilSheaf S F R}
    (hV : HasPeriodicSections S F R V)
    (hV' : ∀ m, ∃ N > 0, ∀ (P : Chart S F) (s : V.obj.obj (op P)), P.level = m → N • s = 0) :
    IsFrobeniusAcyclic S F R V := fun m q s ↦ by
  obtain ⟨n, hn, hs⟩ := hV m q s
  obtain ⟨N, hN, hN'⟩ := hV' m
  refine mem_lisseEtaleTopology_of_models (F := F) (m := m) ((etaleTopology S F).top_mem _)
    fun P f _ hf ↦ ?_
  obtain rfl : P.level = m := hf.level_eq
  obtain ⟨M₀, e₀, -, he₀, -⟩ := Chart.Model.exists_common
    ((Chart.toAffine S F).map f ≫ extendProj _ q) ((Chart.toAffine S F).map f ≫ extendProj _ q)
  have : NeZero (N * n) := ⟨(Nat.mul_pos hN hn).ne'⟩
  obtain ⟨M, b, -, hb, hM⟩ := M₀.exists_finrank_eq (N * n)
  have he : M.hom ≫ (toAffine S k).map (b ≫ e₀) = (Chart.toAffine S F).map f ≫ extendProj _ q := by
    rw [Functor.map_comp, ← Category.assoc, hb, he₀]
  -- the conjugates of the section
  let c (i : ℕ) : V.obj.obj (op P) := V.obj.map (f ≫ extendFrobenius F P.level q i).op s
  have hc (i : ℕ) : c (n + i) = c i := by
    have e : f ≫ extendFrobenius F P.level q (n + i : ℕ) =
        (f ≫ extendFrobenius F P.level q i) ≫ extendFrobenius F P.level q n := by
      rw [Category.assoc, ← extendFrobenius_add, add_comm, Nat.cast_add]
    change V.obj.map _ s = V.obj.map _ s
    rw [e, op_comp, V.obj.map_comp, ModuleCat.comp_apply, hs]
  have hc' (a : ℕ) : ∑ i ∈ Finset.range (a * n), c i = a • ∑ i ∈ Finset.range n, c i := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [add_mul, one_mul, add_comm, Finset.sum_range_add, Finset.sum_congr rfl fun i _ ↦ hc i, ih,
        add_smul, one_smul, add_comm]
  have hc₀ : ∑ i ∈ Finset.range (Module.finrank k M.field), c i = 0 := by
    rw [hM, ← mul_assoc, hc', ← smul_smul, hN' P _ rfl, smul_zero]
  obtain ⟨x, hx⟩ := (M.bijective_map_extendHom V).2 fun i ↦ ∑ j ∈ Finset.range i, c j
  refine ⟨M, b ≫ e₀, he.symm, x, (M.bijective_map_extendHom V).1 (funext fun i ↦ ?_)⟩
  have key (i : ℕ) (hi : i ≤ Module.finrank k M.field) :
      V.obj.map (extendHom M.hom i (le_refl P.level)).op x = ∑ j ∈ Finset.range i, c j := by
    obtain hi | rfl := hi.lt_or_eq
    · exact congrFun hx ⟨i, hi⟩
    · obtain ⟨ψ, hψ, hψ'⟩ := M.exists_frobenius 1
      have e := Chart.Model.comp_extendHom hψ' 0
      rw [hψ, add_zero, one_mul] at e
      rw [hc₀, ← e, op_comp, V.obj.map_comp, ModuleCat.comp_apply]
      refine (congrArg (V.obj.map ψ.op) (congrFun hx ⟨0, Module.finrank_pos⟩)).trans ?_
      exact map_zero _
  have h₁ : extendHom M.hom i (le_refl P.level) ≫ extendFrobenius F P.level M.scheme 1 =
      extendHom M.hom (i + 1 : ℕ) (le_refl P.level) :=
    extend_hom_ext (by simp [Chart.power_comp]) (by simp)
  have h₂ : extendHom M.hom i (le_refl P.level) ≫ extendMap F P.level (b ≫ e₀) =
      f ≫ extendFrobenius F P.level q i :=
    extend_hom_ext (by simp [Chart.power_comp, hf.power_eq]) (by simp [← he])
  change V.obj.map _ (_ - x) = V.obj.map _ (V.obj.map _ s)
  rw [map_sub, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← V.obj.map_comp, ← V.obj.map_comp,
    ← op_comp, ← op_comp, h₁, h₂, key _ i.2, key _ i.2.le, Finset.sum_range_succ,
    add_sub_cancel_left]

/-- The inverse image of a system of torsion sheaves over `k` is acyclic for the Frobenius
automorphism. -/
theorem isFrobeniusAcyclic_toWeilSheaf
    {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)}
    (hK : ∀ m, ∃ N > 0, N • 𝟙 (K.obj (op m)) = 0) :
    IsFrobeniusAcyclic S F R ((toWeilSheaf S F R).obj K) :=
  isFrobeniusAcyclic_of_periodic (hasPeriodicSections_toWeilSheaf K) fun m ↦
    (hK m).imp fun _ ⟨hN, h⟩ ↦ ⟨hN, fun _ s hP ↦ smul_toWeilSheaf_eq_zero (hP ▸ h) s⟩

end WebsterWilliamson.QuotientStack
