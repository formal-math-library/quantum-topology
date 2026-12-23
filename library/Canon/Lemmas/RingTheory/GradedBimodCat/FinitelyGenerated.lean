import Canon.Lemmas.RingTheory.GradedBimodCat.Abelian
import Canon.Lemmas.RingTheory.GradedBimodCat.Shift

/-!
# Finitely generated graded bimodules

A graded bimodule is finitely generated when a finite set of its elements lies in no proper
additive subgroup stable under both actions, that is, when every element is a finite sum of
elements `a · s · b` with `s` in the finite set. The bimodules `R(n)` are finitely generated;
quotients, shifts and direct sums of finitely generated graded bimodules are finitely generated;
the graded bimodule of the finitely supported sequences of elements of `R` is not.
-/

open CategoryTheory MulOpposite

namespace GradedBimodCat

universe u

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- A graded bimodule is finitely generated when some finite set of its elements lies in no
proper additive subgroup that is stable under the left and the right action. -/
def FinitelyGenerated (M : GradedBimodCat 𝒜) : Prop :=
  ∃ S : Finset M.carrier, ∀ K : AddSubgroup M.carrier, (∀ s ∈ S, s ∈ K) →
    (∀ (r : R), ∀ x ∈ K, r • x ∈ K) → (∀ (r : R), ∀ x ∈ K, op r • x ∈ K) → K = ⊤

/-- A graded bimodule is finitely generated exactly when, for some finite set `S`, every element
is a sum of elements `a · s · b` with `s` in `S` and their negatives. -/
theorem finitelyGenerated_iff_closure (M : GradedBimodCat 𝒜) :
    M.FinitelyGenerated ↔ ∃ S : Finset M.carrier,
      AddSubgroup.closure {x : M.carrier | ∃ (a b : R), ∃ s ∈ S, x = a • op b • s} = ⊤ := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S, hS _ (fun s hs => AddSubgroup.subset_closure ⟨1, 1, s, hs, ?_⟩)
      (fun r x hx => ?_) (fun r x hx => ?_)⟩
    · rw [op_one, one_smul, one_smul]
    · induction hx using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨a, b, s, hs, rfl⟩ := hx
        exact AddSubgroup.subset_closure ⟨r * a, b, s, hs, (mul_smul r a _).symm⟩
      | zero => rw [smul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
      | neg x _ hx => rw [smul_neg]; exact neg_mem hx
    · induction hx using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨a, b, s, hs, rfl⟩ := hx
        refine AddSubgroup.subset_closure ⟨a, b * r, s, hs, ?_⟩
        rw [← smul_comm a (op r), ← mul_smul, ← op_mul]
      | zero => rw [smul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
      | neg x _ hx => rw [smul_neg]; exact neg_mem hx
  · rintro ⟨S, hS⟩
    refine ⟨S, fun K h₀ h₁ h₂ => top_le_iff.1 (hS ▸ (AddSubgroup.closure_le K).2 ?_)⟩
    rintro _ ⟨a, b, s, hs, rfl⟩
    exact h₁ a _ (h₂ b _ (h₀ s hs))

/-- The bimodule `R(n)` is finitely generated, by the element `1`. -/
theorem finitelyGenerated_ofRing (n : ℤ) : (ofRing 𝒜 n).FinitelyGenerated :=
  ⟨{(1 : R)}, fun K h₀ h₁ _ => (AddSubgroup.eq_top_iff' K).2 fun (x : R) => by
    have h := h₁ x (1 : R) (h₀ (1 : R) (Finset.mem_singleton_self _))
    have e : x • (1 : R) = x := mul_one x
    exact e ▸ h⟩

/-- The image of a finitely generated graded bimodule under a morphism onto another one is
finitely generated: quotients of finitely generated graded bimodules are finitely generated. -/
theorem FinitelyGenerated.of_surjective {M N : GradedBimodCat 𝒜} (hM : M.FinitelyGenerated)
    (f : M ⟶ N) (hf : Function.Surjective f.1) : N.FinitelyGenerated := by
  classical
  obtain ⟨S, hS⟩ := hM
  refine ⟨S.image f.1, fun K h₀ h₁ h₂ => (AddSubgroup.eq_top_iff' K).2 fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  have h := hS (K.comap f.1) (fun s hs => h₀ _ (Finset.mem_image_of_mem _ hs))
    (fun r x hx => by
      rw [AddSubgroup.mem_comap] at hx ⊢
      rw [f.2.1]
      exact h₁ r _ hx)
    (fun r x hx => by
      rw [AddSubgroup.mem_comap] at hx ⊢
      rw [f.2.2.1]
      exact h₂ r _ hx)
  have hx : x ∈ K.comap f.1 := h ▸ AddSubgroup.mem_top x
  exact hx

/-- Finite generation is invariant under isomorphism. -/
theorem FinitelyGenerated.of_iso {M N : GradedBimodCat 𝒜} (hM : M.FinitelyGenerated)
    (e : M ≅ N) : N.FinitelyGenerated :=
  hM.of_surjective e.hom fun y => ⟨e.inv.1 y, congrArg (fun k : N ⟶ N => k.1 y) e.inv_hom_id⟩

/-- A graded bimodule is finitely generated exactly when its shifts are. -/
theorem finitelyGenerated_shift_iff (M : GradedBimodCat 𝒜) (n : ℤ) :
    (M.shift n).FinitelyGenerated ↔ M.FinitelyGenerated :=
  Iff.rfl

/-- The direct sum of two graded bimodules is finitely generated exactly when both are. -/
theorem finitelyGenerated_prod_iff (M N : GradedBimodCat 𝒜) :
    (M.prod N).FinitelyGenerated ↔ M.FinitelyGenerated ∧ N.FinitelyGenerated := by
  classical
  constructor
  · intro h
    exact ⟨h.of_surjective (prodFst M N) fun x => ⟨(x, 0), rfl⟩,
      h.of_surjective (prodSnd M N) fun y => ⟨(0, y), rfl⟩⟩
  · rintro ⟨⟨S, hS⟩, ⟨T, hT⟩⟩
    refine ⟨S.image (prodInl M N).1 ∪ T.image (prodInr M N).1,
      fun K h₀ h₁ h₂ => (AddSubgroup.eq_top_iff' K).2 fun (x : M.carrier × N.carrier) => ?_⟩
    have hl := hS (K.comap (prodInl M N).1)
      (fun s hs => h₀ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)))
      (fun r x hx => by
        rw [AddSubgroup.mem_comap] at hx ⊢
        rw [(prodInl M N).2.1]
        exact h₁ r _ hx)
      (fun r x hx => by
        rw [AddSubgroup.mem_comap] at hx ⊢
        rw [(prodInl M N).2.2.1]
        exact h₂ r _ hx)
    have hr := hT (K.comap (prodInr M N).1)
      (fun s hs => h₀ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)))
      (fun r x hx => by
        rw [AddSubgroup.mem_comap] at hx ⊢
        rw [(prodInr M N).2.1]
        exact h₁ r _ hx)
      (fun r x hx => by
        rw [AddSubgroup.mem_comap] at hx ⊢
        rw [(prodInr M N).2.2.1]
        exact h₂ r _ hx)
    have h1 : (x.1, (0 : N.carrier)) ∈ K :=
      (hl ▸ AddSubgroup.mem_top x.1 : x.1 ∈ K.comap (prodInl M N).1)
    have h2 : ((0 : M.carrier), x.2) ∈ K :=
      (hr ▸ AddSubgroup.mem_top x.2 : x.2 ∈ K.comap (prodInr M N).1)
    have e : x = (x.1, (0 : N.carrier)) + ((0 : M.carrier), x.2) :=
      Prod.ext (add_zero x.1).symm (zero_add x.2).symm
    rw [e]
    exact add_mem h1 h2

/-- A graded sub-bimodule is finitely generated as soon as finitely many of its elements lie in
no smaller additive subgroup of the bimodule stable under both actions. -/
theorem finitelyGenerated_sub (M : GradedBimodCat 𝒜) (K : AddSubgroup M.carrier)
    (h₁ : ∀ (r : R), ∀ x ∈ K, r • x ∈ K) (h₂ : ∀ (r : R), ∀ x ∈ K, op r • x ∈ K)
    (h₃ : ∀ i, ∀ x ∈ K, M.proj i x ∈ K) (S : Finset M.carrier) (hSK : ∀ s ∈ S, s ∈ K)
    (hS : ∀ K' : AddSubgroup M.carrier, (∀ s ∈ S, s ∈ K') → (∀ (r : R), ∀ x ∈ K', r • x ∈ K') →
      (∀ (r : R), ∀ x ∈ K', op r • x ∈ K') → K ≤ K') : (M.sub K h₁ h₂ h₃).FinitelyGenerated := by
  classical
  have hι : Function.Injective (M.subι K h₁ h₂ h₃).1 := Subtype.val_injective
  refine ⟨S.preimage (M.subι K h₁ h₂ h₃).1 hι.injOn,
    fun K'' h₀ h₁' h₂' => (AddSubgroup.eq_top_iff' K'').2 fun x => ?_⟩
  have h := hS (K''.map (M.subι K h₁ h₂ h₃).1)
    (fun s hs => ⟨⟨s, hSK s hs⟩, h₀ _ (Finset.mem_preimage.2 hs), rfl⟩)
    (fun r x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨r • y, h₁' r y hy, (M.subι K h₁ h₂ h₃).2.1 r y⟩)
    (fun r x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨op r • y, h₂' r y hy, (M.subι K h₁ h₂ h₃).2.2.1 r y⟩)
  obtain ⟨y, hy, hyx⟩ := h (Subtype.property (p := fun y => y ∈ K) x)
  exact hι hyx ▸ hy

/-! ### A graded bimodule that is not finitely generated -/

variable (𝒜)

/-- The graded bimodule of the finitely supported sequences of elements of `R`, the direct sum
of countably many copies of `R`: the two actions are on each term, and a sequence has degree `d`
when all its terms have. -/
noncomputable def sequences : GradedBimodCat 𝒜 where
  carrier := ℕ →₀ R
  piece := fun d =>
    { carrier := {f | ∀ n, f n ∈ 𝒜 d}
      add_mem' := fun hf hg n => add_mem (hf n) (hg n)
      zero_mem' := fun _ => zero_mem _
      neg_mem' := fun hf n => neg_mem (hf n) }
  isGrading := by
    classical
    refine ⟨GradedBimod.isInternal_of_proj _
      (fun i => Finsupp.mapRange.addMonoidHom (GradedRing.proj 𝒜 i))
      (fun i x n => SetLike.coe_mem _)
      (fun i x hx => Finsupp.ext fun n => DirectSum.decompose_of_mem_same 𝒜 (hx n))
      (fun i j hij x hx => Finsupp.ext fun n => DirectSum.decompose_of_mem_ne 𝒜 (hx n) hij.symm)
      (fun x => ⟨x.support.biUnion fun n => (DirectSum.decompose 𝒜 (x n)).support,
        Finsupp.ext fun n => ?_⟩),
      fun hr hm n => SetLike.mul_mem_graded hr (hm n), fun {i j r m} hr hm n => ?_⟩
    · rw [Finsupp.finsetSum_apply]
      change ∑ i ∈ _, ((DirectSum.decompose 𝒜 (x n) i : 𝒜 i) : R) = x n
      by_cases hn : n ∈ x.support
      · rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem
          (fun n => (DirectSum.decompose 𝒜 (x n)).support) hn) fun i _ hi => ?_]
        · exact DirectSum.sum_support_decompose 𝒜 (x n)
        · rw [DFinsupp.notMem_support_iff] at hi
          rw [hi]
          rfl
      · rw [Finsupp.notMem_support_iff] at hn
        rw [hn]
        simp
    · change m n * r ∈ 𝒜 (i + j)
      rw [add_comm]
      exact SetLike.mul_mem_graded (hm n) hr

/-- The graded bimodule of the finitely supported sequences of elements of `R` is not finitely
generated, unless `R` is zero: the terms of finitely many sequences vanish from some index on. -/
theorem not_finitelyGenerated_sequences [Nontrivial R] : ¬ (sequences 𝒜).FinitelyGenerated := by
  rintro ⟨S, hS⟩
  let N : ℕ := S.sup (fun f : ℕ →₀ R => f.support.sup id) + 1
  let K : AddSubgroup (ℕ →₀ R) :=
    { carrier := {f | ∀ n, N ≤ n → f n = 0}
      add_mem' := fun {f g} hf hg n hn => by rw [Finsupp.add_apply, hf n hn, hg n hn, add_zero]
      zero_mem' := fun _ _ => rfl
      neg_mem' := fun {f} hf n hn => by rw [Finsupp.neg_apply, hf n hn, neg_zero] }
  have hK : K = ⊤ := hS K
    (fun (f : ℕ →₀ R) hf n hn => by
      by_contra h
      have h1 : n ≤ f.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
      have h2 : f.support.sup id ≤ S.sup (fun f : ℕ →₀ R => f.support.sup id) :=
        Finset.le_sup (f := fun f : ℕ →₀ R => f.support.sup id) hf
      have h3 : S.sup (fun f : ℕ →₀ R => f.support.sup id) + 1 ≤ n := hn
      omega)
    (fun r (f : ℕ →₀ R) hf n hn => by
      change r • f n = 0
      rw [hf n hn, smul_zero])
    (fun r (f : ℕ →₀ R) hf n hn => by
      change op r • f n = 0
      rw [hf n hn, smul_zero])
  have h1 : Finsupp.single N (1 : R) ∈ K := hK ▸ AddSubgroup.mem_top _
  exact one_ne_zero ((Finsupp.single_eq_same (a := N) (b := (1 : R))).symm.trans (h1 N le_rfl))

end GradedBimodCat
