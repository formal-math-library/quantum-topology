/-
Root vectors and a finite spanning set of the Lie algebra of a reductive root datum.
-/
import Canon.Lemmas.QuantumGroup.Classical.LieSubalgebra
import Canon.Lemmas.QuantumGroup.ClassicalWeights
import Canon.Lemmas.QuantumGroup.ReductiveFrobenius.Existence

/-!
# Root vectors

The image of the Lie algebra of a root datum in its enveloping algebra is spanned by finitely
many coweights and finitely many vectors of nonzero weight: the brackets of the Chevalley
generators span a finite-dimensional Lie algebra, as they do in the enveloping algebra of the
Cartan datum.

## Main results

* `ShortProofs.GoodLocus.exists_rootVectors`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ShortProofs.GoodLocus

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.envelopingAlgebra
  QuantumGroup.Classical

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- An element of the Lie algebra in `U(𝔤)` on which the coweights act by the values at `β`. -/
def IsWeightVector (β : Λ) (x : G.envelopingAlgebra ℂ) : Prop :=
  x ∈ LinearMap.range (ιLinear G ℂ) ∧ ∀ μ : Λ →+ ℤ,
    ι G ℂ (lieAlgebra.h G ℂ μ) * x - x * ι G ℂ (lieAlgebra.h G ℂ μ) = (μ β : ℂ) • x

variable {G}

/-- Brackets add weights. -/
theorem IsWeightVector.lie {β γ : Λ} {x y : G.envelopingAlgebra ℂ} (hx : IsWeightVector G β x)
    (hy : IsWeightVector G γ y) : IsWeightVector G (β + γ) ⁅x, y⁆ := by
  obtain ⟨⟨a, rfl⟩, hx'⟩ := hx
  obtain ⟨⟨b, rfl⟩, hy'⟩ := hy
  refine ⟨⟨⁅a, b⁆, ι_lie G ℂ a b⟩, fun μ => ?_⟩
  have ha := hx' μ
  have hb := hy' μ
  rw [← Ring.lie_def] at ha hb ⊢
  rw [leibniz_lie, ha, hb, smul_lie, lie_smul, ← add_smul, map_add, Int.cast_add]

/-- A right-normed bracket of weight vectors has the sum of their weights. -/
theorem isWeightVector_rbracket {g : I → G.envelopingAlgebra ℂ} {γ : I → Λ}
    (hg : ∀ i, IsWeightVector G (γ i) (g i)) :
    ∀ u : List I, IsWeightVector G (u.map γ).sum (rbracket g u)
  | [] => by simp [rbracket, IsWeightVector]
  | [i] => by simpa [rbracket] using hg i
  | i :: j :: u => by
    rw [List.map_cons, List.sum_cons, rbracket]
    exact (hg i).lie (isWeightVector_rbracket hg (j :: u))

omit [Fintype I] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- An algebra map carries brackets of a family to brackets of its image. -/
theorem map_rbracket {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (φ : A →ₐ[ℂ] B)
    {g : I → A} {g' : I → B} (hg : ∀ i, φ (g i) = g' i) :
    ∀ u : List I, φ (rbracket g u) = rbracket g' u
  | [] => by simp [rbracket]
  | [i] => by simpa [rbracket] using hg i
  | i :: j :: u => by
    rw [rbracket, rbracket, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul, hg,
      map_rbracket φ hg (j :: u)]

/-- The sum of the simple roots of a nonempty word is not zero. -/
theorem sum_root_ne_zero [DecidableEq I] {w : List I} (hw : G.cartan.IsLongestWord w) (i : I)
    (u : List I) : ((i :: u).map fun j => G.root j).sum ≠ 0 := by
  intro h0
  have key : ∀ (v : List I) (j : I),
      G.coroot j (v.map fun l => G.root l).sum = G.cartan.simpleCoroot j (wordWeight v) := by
    intro v j
    induction v with
    | nil => simp [wordWeight]
    | cons l v ih =>
      rw [List.map_cons, List.sum_cons, map_add, wordWeight_cons, map_add, ih, G.coroot_root,
        CartanDatum.simpleCoroot_single, one_mul]
  have h1 := eq_zero_of_simpleCoroot_eq_zero hw (wordWeight (i :: u))
    fun j => by rw [← key, h0, map_zero]
  have h2 := wordWeight_pos_of_mem (u := i :: u) List.mem_cons_self
  rw [h1] at h2
  exact lt_irrefl _ h2

variable (G)

/-- **Root vectors.** -/
theorem exists_rootVectors :
    ∃ (n : ℕ) (x : Fin n → G.envelopingAlgebra ℂ) (m : ℕ) (μ : Fin m → Λ →+ ℤ),
      (∀ r, ∃ β : Λ, β ≠ 0 ∧ IsWeightVector G β (x r)) ∧
      LinearMap.range (ιLinear G ℂ) ≤ Submodule.span ℂ (Set.range x) ⊔
        Submodule.span ℂ (Set.range fun j => ι G ℂ (lieAlgebra.h G ℂ (μ j))) := by
  classical
  let e' := fun i => ι G ℂ (lieAlgebra.e G ℂ i)
  let f' := fun i => ι G ℂ (lieAlgebra.f G ℂ i)
  let h' := fun i => ι G ℂ (lieAlgebra.h G ℂ (G.coroot i))
  let hmap : (Λ →+ ℤ) →+ G.envelopingAlgebra ℂ :=
    (ιLinear G ℂ).toAddMonoidHom.comp (lieAlgebra.hHom G ℂ)
  obtain ⟨w, hw⟩ := G.cartan.exists_isLongestWord_iff.2 G.isFiniteType
  have hfam : IsChevalleyFamily ℂ G.cartan e' f' h' :=
    QuantumGroup.ReductiveDatum.envelopingAlgebra.isChevalleyFamily
  obtain ⟨φ, hH, hE, hF⟩ := CartanDatum.Enveloping.exists_lift_of_isChevalleyFamily hfam
  -- the span of the brackets is finite-dimensional
  have hfin : (chevalleySpan ℂ e' f' h').FG := by
    have := (CartanDatum.Enveloping.isChevalleyFamily G.cartan).finiteDimensional_chevalleySpan
      (CartanDatum.Enveloping.adjoin_generators G.cartan) w hw
    suffices chevalleySpan ℂ e' f' h' = (chevalleySpan ℂ (CartanDatum.Enveloping.e G.cartan)
        (CartanDatum.Enveloping.f G.cartan) (CartanDatum.Enveloping.h G.cartan)).map
        φ.toLinearMap by
      rw [this]
      exact (Submodule.fg_iff_finiteDimensional _).2 ‹_› |>.map _
    rw [chevalleySpan, chevalleySpan, Submodule.map_span, Set.image_union, Set.image_union,
      ← Set.range_comp, ← Set.range_comp, ← Set.range_comp]
    congr
    · exact funext fun i => (hH i).symm
    · exact funext fun u => (map_rbracket φ hE u).symm
    · exact funext fun u => (map_rbracket φ hF u).symm
  -- the generators of nonzero weight
  have hew : ∀ i, IsWeightVector G (G.root i) (e' i) := fun i =>
    ⟨⟨_, rfl⟩, fun μ => by
      change ι G ℂ _ * ι G ℂ _ - ι G ℂ _ * ι G ℂ _ = _
      rw [← ι_lie, lieAlgebra.lie_h_e]
      exact (ιLinear G ℂ).map_smul _ _⟩
  have hfw : ∀ i, IsWeightVector G (-G.root i) (f' i) := fun i =>
    ⟨⟨_, rfl⟩, fun μ => by
      change ι G ℂ _ * ι G ℂ _ - ι G ℂ _ * ι G ℂ _ = _
      rw [← ι_lie, lieAlgebra.lie_h_f, map_neg, Int.cast_neg, neg_smul]
      exact ((ιLinear G ℂ).map_neg _).trans (congrArg _ ((ιLinear G ℂ).map_smul _ _))⟩
  have hgen : ∀ y ∈ Set.range h' ∪ Set.range (rbracket e') ∪ Set.range (rbracket f'),
      (∃ β : Λ, β ≠ 0 ∧ IsWeightVector G β y) ∨ y ∈ AddMonoidHom.range hmap := by
    rintro _ ((⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩)
    · exact Or.inr ⟨G.coroot i, rfl⟩
    · rcases u with _ | ⟨i, u⟩
      · exact Or.inr ⟨0, by simp [rbracket]⟩
      · exact Or.inl ⟨_, sum_root_ne_zero hw i u, isWeightVector_rbracket hew (i :: u)⟩
    · rcases u with _ | ⟨i, u⟩
      · exact Or.inr ⟨0, by simp [rbracket]⟩
      · refine Or.inl ⟨_, fun h0 => sum_root_ne_zero hw i u ?_,
          isWeightVector_rbracket hfw (i :: u)⟩
        rw [← neg_eq_zero, List.sum_neg, List.map_map]
        exact h0
  obtain ⟨T, hT, hTspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfin
  let X := T.filter fun y => ∃ β : Λ, β ≠ 0 ∧ IsWeightVector G β y
  have : Module.Finite ℤ (Λ →+ ℤ) := Module.Finite.equiv (addMonoidHomLequivInt ℤ).symm
  obtain ⟨m, μ, hμ⟩ := Module.Finite.exists_fin (R := ℤ) (M := Λ →+ ℤ)
  set Hs := Submodule.span ℂ (Set.range fun j => ι G ℂ (lieAlgebra.h G ℂ (μ j))) with hHs
  have hHμ : ∀ ν : Λ →+ ℤ, hmap ν ∈ Hs := fun ν => by
    have hν : ν ∈ Submodule.span ℤ (Set.range μ) := hμ ▸ Submodule.mem_top
    induction hν using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]; exact Hs.smul_mem _ ha
  refine ⟨X.card, fun r => (X.equivFin.symm r : G.envelopingAlgebra ℂ), m, μ,
    fun r => (Finset.mem_filter.1 (X.equivFin.symm r).2).2, ?_⟩
  set P := Submodule.span ℂ (Set.range fun r => (X.equivFin.symm r : G.envelopingAlgebra ℂ)) ⊔ Hs
    with hP
  -- the brackets of weight vectors and coweights
  have hW : chevalleySpan ℂ e' f' h' ≤ P := by
    rw [chevalleySpan, hTspan]
    refine Submodule.span_le.2 fun y hy => ?_
    rcases hgen y (hT hy) with hy' | ⟨ν, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨X.equivFin
        ⟨y, Finset.mem_filter.2 ⟨hy, hy'⟩⟩, by simp⟩)
    · exact Submodule.mem_sup_right (hHμ ν)
  set Q := chevalleySpan ℂ e' f' h' ⊔ Submodule.span ℂ (Set.range hmap) with hQ
  have hQP : Q ≤ P := sup_le hW (Submodule.span_le.2 (by
    rintro _ ⟨ν, rfl⟩
    exact Submodule.mem_sup_right (hHμ ν)))
  have hhW : ∀ ν, ∀ y ∈ chevalleySpan ℂ e' f' h', ⁅hmap ν, y⁆ ∈ chevalleySpan ℂ e' f' h' := by
    intro ν y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      rcases hgen y hy with ⟨β, -, hβ⟩ | ⟨ν', rfl⟩
      · rw [Ring.lie_def]
        exact (hβ.2 ν).symm ▸ Submodule.smul_mem _ _ (Submodule.subset_span hy)
      · have h0 : ⁅hmap ν, hmap ν'⁆ = 0 := by
          change ⁅ι G ℂ _, ι G ℂ _⁆ = 0
          rw [Ring.lie_def, ← ι_lie, lieAlgebra.hHom_apply, lieAlgebra.hHom_apply,
            lieAlgebra.lie_h_h]
          exact (ιLinear G ℂ).map_zero
        rw [h0]
        exact zero_mem _
    | zero => rw [lie_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
    | smul c a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ c ha
  have hQlie : ∀ y ∈ Q, ∀ z ∈ Q, ⁅y, z⁆ ∈ Q := by
    intro y hy z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hz
    have hHW : ∀ b ∈ Submodule.span ℂ (Set.range hmap), ∀ y ∈ chevalleySpan ℂ e' f' h',
        ⁅b, y⁆ ∈ chevalleySpan ℂ e' f' h' := fun b hb y hy => by
      induction hb using Submodule.span_induction with
      | mem x hx => obtain ⟨ν, rfl⟩ := hx; exact hhW ν y hy
      | zero => rw [zero_lie]; exact zero_mem _
      | add _ _ _ _ h₁ h₂ => rw [add_lie]; exact add_mem h₁ h₂
      | smul r _ _ h₁ => rw [smul_lie]; exact Submodule.smul_mem _ r h₁
    have hbd : ⁅b, d⁆ = 0 := by
      clear hy hz
      induction hb, hd using Submodule.span_induction₂ with
      | mem_mem x y hx hy =>
        obtain ⟨ν, rfl⟩ := hx
        obtain ⟨ν', rfl⟩ := hy
        change ⁅ι G ℂ _, ι G ℂ _⁆ = 0
        rw [Ring.lie_def, ← ι_lie, lieAlgebra.hHom_apply, lieAlgebra.hHom_apply,
          lieAlgebra.lie_h_h]
        exact (ιLinear G ℂ).map_zero
      | zero_left => exact zero_lie _
      | zero_right => exact lie_zero _
      | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_lie, h₁, h₂, add_zero]
      | add_right _ _ _ _ _ _ h₁ h₂ => rw [lie_add, h₁, h₂, add_zero]
      | smul_left r _ _ _ _ h₁ => rw [smul_lie, h₁, smul_zero]
      | smul_right r _ _ _ _ h₁ => rw [lie_smul, h₁, smul_zero]
    rw [add_lie, lie_add, lie_add, hbd, add_zero, ← lie_skew a d]
    exact Submodule.mem_sup_left (add_mem (add_mem (hfam.lie_mem_chevalleySpan ha hc)
      (Submodule.neg_mem _ (hHW d hd a ha))) (hHW b hb c hc))
  let S : LieSubalgebra ℂ (G.lieAlgebra ℂ) :=
    { Q.comap (ιLinear G ℂ) with
      lie_mem' := fun {x y} hx hy => by
        change ι G ℂ ⁅x, y⁆ ∈ Q
        rw [ι_lie, ← Ring.lie_def]
        exact hQlie _ hx _ hy }
  rintro _ ⟨x, rfl⟩
  refine hQP (lieAlgebra.mem_of_generators G ℂ S (fun ν => ?_) (fun i => ?_) (fun i => ?_) x)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨ν, rfl⟩)
  · exact Submodule.mem_sup_left (rbracket_e_mem_chevalleySpan [i])
  · exact Submodule.mem_sup_left (rbracket_f_mem_chevalleySpan [i])

end ShortProofs.GoodLocus

end
