import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SumOfSimples

/-!
# Embeddings of sums of simples

A sum of simples embeds with a retraction in a sum of simples with the same highest weights among
its own, carrying each summand, and each of its weight spaces, onto that of the same weight.

## Main results

* `Canon.WeightRepresentation.Summands.exists_embedding`
-/

noncomputable section

open CategoryTheory

namespace Canon.WeightRepresentation.Summands

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}
  {W Z : WeightRepresentation D.weightLattice q} {ι R : Type} [Fintype ι]

/-- A sum of simples embeds with a retraction in one that has its highest weights. -/
theorem exists_embedding (S : Summands W ι) (T : Summands Z R)
    (hsum : ∀ w, ∑ i, (S.incl i).toLinearMap ((S.proj i).toLinearMap w) = w)
    (horth : ∀ i j, i ≠ j → ∀ x, (S.proj i).toLinearMap ((S.incl j).toLinearMap x) = 0)
    (horth' : ∀ r s, r ≠ s → ∀ x, (T.proj r).toLinearMap ((T.incl s).toLinearMap x) = 0)
    (f : ι → R) (hf : Function.Injective f) (hwt : ∀ i, T.wt (f i) = S.wt i) :
    ∃ (j : W ⟶ Z) (p : Z ⟶ W), j ≫ p = 𝟙 W ∧
      (∀ z, j.toLinearMap (p.toLinearMap z) =
        ∑ i, (T.incl (f i)).toLinearMap ((T.proj (f i)).toLinearMap z)) ∧
      ∀ i μ, ((S.rep i).weightSpace μ).map (j.toLinearMap ∘ₗ (S.incl i).toLinearMap) =
        ((T.rep (f i)).weightSpace μ).map (T.incl (f i)).toLinearMap := by
  classical
  let e : ∀ i, S.rep i ≅ T.rep (f i) := fun i =>
    ((S.isHighest i).nonempty_iso_of_eq ((hwt i) ▸ T.isHighest (f i))).some
  let j : W ⟶ Z := ∑ i, S.proj i ≫ (e i).hom ≫ T.incl (f i)
  let p : Z ⟶ W := ∑ i, T.proj (f i) ≫ (e i).inv ≫ S.incl i
  have lin : ∀ {A B : WeightRepresentation D.weightLattice q} (g : ι → (A ⟶ B)) x,
      (∑ i, g i).toLinearMap x = ∑ i, (g i).toLinearMap x := fun {A B} g x =>
    (LinearMap.congr_fun (map_sum (AddMonoidHom.mk'
      (fun h : A ⟶ B => h.toLinearMap) fun _ _ => rfl) g Finset.univ) x).trans
      (LinearMap.sum_apply _ _ _)
  have hj : ∀ i x, j.toLinearMap ((S.incl i).toLinearMap x) =
      (T.incl (f i)).toLinearMap ((e i).hom.toLinearMap x) := fun i x => by
    rw [lin, Finset.sum_eq_single i (fun s _ hs => by simp [horth s i hs x]) (by simp)]
    simp [S.proj_incl]
  have hp : ∀ i x, p.toLinearMap ((T.incl (f i)).toLinearMap x) =
      (S.incl i).toLinearMap ((e i).inv.toLinearMap x) := fun i x => by
    rw [lin, Finset.sum_eq_single i
      (fun s _ hs => by simp [horth' (f s) (f i) (fun h => hs (hf h)) x]) (by simp)]
    simp [T.proj_incl]
  have he : ∀ i x, (e i).inv.toLinearMap ((e i).hom.toLinearMap x) = x := fun i x =>
    LinearMap.congr_fun (congrArg Hom.toLinearMap (e i).hom_inv_id) x
  have he' : ∀ i x, (e i).hom.toLinearMap ((e i).inv.toLinearMap x) = x := fun i x =>
    LinearMap.congr_fun (congrArg Hom.toLinearMap (e i).inv_hom_id) x
  refine ⟨j, p, hom_ext (LinearMap.ext fun w => ?_), fun z => ?_, fun i μ => ?_⟩
  · change p.toLinearMap (j.toLinearMap w) = w
    conv_lhs => rw [← hsum w]
    rw [map_sum, map_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hsum w)
    rw [hj, hp, he]
  · rw [show p.toLinearMap z = _ from lin _ z, map_sum]
    simp [hj, he']
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, (e i).hom.map_mem μ x hx, (hj i x).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, (e i).inv.map_mem μ y hy, by simp [hj, he']⟩

end Canon.WeightRepresentation.Summands

end
