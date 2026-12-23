import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.SlotTrees
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidLevels

/-!
# Deep pure braids on given positions

Modulo the next term of the lower central series, a deep pure braid on some of the strands is
determined by those strands and not by the way they are brought together. So the deep pure braids
supported on a set of positions form, one step deeper, a copy of the deep pure braids on as many
strands.

## Main definitions

* `Canon.BraidGroup.supported`: the deep pure braids on a set of positions, up to deeper ones.

## Main results

* `Canon.BraidGroup.exists_conj_inclusion_of_mem_supported`
* `Canon.BraidGroup.conj_mem_supported`
-/

noncomputable section

namespace Canon.BraidGroup

variable {k l m n : ℕ} {S T : Finset (Fin n)}

/-- The pure braids of depth `k` on the positions in `S`, up to pure braids of depth `k + 1`. -/
def supported (k : ℕ) (S : Finset (Fin n)) : Subgroup (BraidGroup n) :=
  (pureBraidGroup n).lowerCentralSeries (k + 1) ⊔
    Subgroup.closure {x | ∃ (m : ℕ) (h : m ≤ n) (g : BraidGroup n) (z : BraidGroup m),
      z ∈ (pureBraidGroup m).lowerCentralSeries k ∧
      (∀ i : Fin m, toPerm g (i.castLE h) ∈ S) ∧ x = g * inclusion h z * g⁻¹}

theorem lowerCentralSeries_succ_le_supported (k : ℕ) (S : Finset (Fin n)) :
    (pureBraidGroup n).lowerCentralSeries (k + 1) ≤ supported k S :=
  le_sup_left

/-- A deep braid on the first strands, brought to positions in `S`, is supported on `S`. -/
theorem conj_inclusion_mem_supported (h : m ≤ n) {z : BraidGroup m}
    (hz : z ∈ (pureBraidGroup m).lowerCentralSeries k) {g : BraidGroup n}
    (hg : ∀ i : Fin m, toPerm g (i.castLE h) ∈ S) :
    g * inclusion h z * g⁻¹ ∈ supported k S :=
  Subgroup.mem_sup_right (Subgroup.subset_closure ⟨m, h, g, z, hz, hg, rfl⟩)

/-- A subgroup contains the supported braids when it contains the deeper ones and the braids on
the first strands brought to positions in `S`. -/
theorem supported_le_of {H : Subgroup (BraidGroup n)}
    (hdeep : (pureBraidGroup n).lowerCentralSeries (k + 1) ≤ H)
    (hgen : ∀ (m : ℕ) (h : m ≤ n) (g : BraidGroup n) (z : BraidGroup m),
      z ∈ (pureBraidGroup m).lowerCentralSeries k → (∀ i : Fin m, toPerm g (i.castLE h) ∈ S) →
      g * inclusion h z * g⁻¹ ∈ H) :
    supported k S ≤ H :=
  sup_le hdeep <| (Subgroup.closure_le H).2 <| by
    rintro _ ⟨m, h, g, z, hz, hg, rfl⟩
    exact hgen m h g z hz hg

theorem supported_le (k : ℕ) (S : Finset (Fin n)) :
    supported k S ≤ (pureBraidGroup n).lowerCentralSeries k :=
  supported_le_of (Subgroup.lowerCentralSeries_antitone _ k.le_succ) fun _ h g _ hz _ =>
    conj_mem_lowerCentralSeries (inclusion_mem_lowerCentralSeries h hz) g

theorem supported_mono (k : ℕ) (hST : S ⊆ T) : supported k S ≤ supported k T :=
  supported_le_of (lowerCentralSeries_succ_le_supported k T) fun _ h _ _ hz hg =>
    conj_inclusion_mem_supported h hz fun i => hST (hg i)

/-- Every deep pure braid is supported on all the positions. -/
theorem mem_supported_univ {x : BraidGroup n}
    (hx : x ∈ (pureBraidGroup n).lowerCentralSeries k) :
    x ∈ supported k (Finset.univ : Finset (Fin n)) := by
  simpa [inclusion_le_refl] using
    conj_inclusion_mem_supported le_rfl hx (g := 1) (S := Finset.univ) fun _ => Finset.mem_univ _

/-- Conjugation moves the positions along its permutation. -/
theorem conj_mem_supported (g : BraidGroup n) {x : BraidGroup n} (hx : x ∈ supported k S) :
    g * x * g⁻¹ ∈ supported k (S.map (toPerm g).toEmbedding) := by
  refine supported_le_of (H := (supported k _).comap (MulAut.conj g).toMonoidHom) ?_ ?_ hx
  · intro y hy
    exact lowerCentralSeries_succ_le_supported k _ (conj_mem_lowerCentralSeries hy g)
  · intro m h a z hz ha
    have := conj_inclusion_mem_supported h hz (g := g * a) (S := S.map (toPerm g).toEmbedding)
      fun i => Finset.mem_map.2 ⟨_, ha i, by simp⟩
    show g * (a * inclusion h z * a⁻¹) * g⁻¹ ∈ supported k (S.map (toPerm g).toEmbedding)
    simpa [mul_assoc] using this

/-- A braid supported on positions to which `g` brings the first `m` strands is, one step deeper,
the conjugate by `g` of a deep pure braid on `m` strands. -/
theorem exists_conj_inclusion_of_mem_supported (h : m ≤ n) {g : BraidGroup n}
    (hg : ∀ a ∈ S, ∃ i : Fin m, toPerm g (i.castLE h) = a) {x : BraidGroup n}
    (hx : x ∈ supported k S) :
    ∃ z ∈ (pureBraidGroup m).lowerCentralSeries k,
      x * (g * inclusion h z * g⁻¹)⁻¹ ∈ (pureBraidGroup n).lowerCentralSeries (k + 1) := by
  set φ := (MulAut.conj g).toMonoidHom.comp (inclusion h) with hφ
  suffices hle : supported k S ≤ (pureBraidGroup n).lowerCentralSeries (k + 1) ⊔
      ((pureBraidGroup m).lowerCentralSeries k).map φ by
    obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 (hle hx)
    exact ⟨z, hz, by rwa [show g * inclusion h z * g⁻¹ = φ z from rfl, mul_inv_cancel_right]⟩
  refine supported_le_of le_sup_left fun l hl a z hz ha => ?_
  choose f hf using fun j : Fin l => hg _ (ha j)
  have hinj : Function.Injective f := fun i j hij => by
    have := congrArg (fun p => toPerm g (Fin.castLE h p)) hij
    simp only [hf] at this
    exact Fin.castLE_injective hl ((toPerm a).injective this)
  have hlm : l ≤ m := by simpa using Fintype.card_le_of_injective f hinj
  obtain ⟨u, hu⟩ := exists_toPerm_apply hlm f hinj
  obtain ⟨p, hp, he⟩ := exists_pure_conj hl z (u := a) (u' := g * inclusion h u) fun j => by
    rw [map_mul, Equiv.Perm.mul_apply,
      show Fin.castLE hl j = Fin.castLE h (Fin.castLE hlm j) from rfl,
      (toPerm_inclusion_apply h u).1, hu]
    exact (hf j).symm
  have hy : g * inclusion h u * inclusion hl z * (g * inclusion h u)⁻¹ =
      φ (u * inclusion hlm z * u⁻¹) := by
    simp [hφ, inclusion_inclusion, mul_assoc]
  rw [he, hy]
  set y := φ (u * inclusion hlm z * u⁻¹) with hy'
  rw [show p * y * p⁻¹ = p * y * p⁻¹ * y⁻¹ * y by group]
  refine mul_mem (Subgroup.mem_sup_left (conj_mul_inv_mem_lowerCentralSeries hp ?_))
    (Subgroup.mem_sup_right (Subgroup.mem_map_of_mem φ ?_))
  · exact conj_mem_lowerCentralSeries (inclusion_mem_lowerCentralSeries h
      (conj_mem_lowerCentralSeries (inclusion_mem_lowerCentralSeries hlm hz) u)) g
  · exact conj_mem_lowerCentralSeries (inclusion_mem_lowerCentralSeries hlm hz) u

/-- A braid that keeps each position of `S` commutes, one step deeper, with the braids supported
on `S`. -/
theorem conj_mul_inv_mem_of_mem_supported {g : BraidGroup n} (hg : ∀ a ∈ S, toPerm g a = a)
    {x : BraidGroup n} (hx : x ∈ supported k S) :
    g * x * g⁻¹ * x⁻¹ ∈ (pureBraidGroup n).lowerCentralSeries (k + 1) := by
  set N := (pureBraidGroup n).lowerCentralSeries (k + 1) with hN
  have hnormal : N.Normal := normal_lowerCentralSeries_pure (k + 1) n
  suffices hle : supported k S ≤ MonoidHom.eqLocus
      ((QuotientGroup.mk' N).comp (MulAut.conj g).toMonoidHom) (QuotientGroup.mk' N) by
    rw [← div_eq_mul_inv]
    exact (QuotientGroup.eq_iff_div_mem (N := N)).1 (hle hx)
  refine supported_le_of (fun y hy => ?_) fun m h a z hz ha => ?_
  · exact ((QuotientGroup.eq_one_iff (N := N) _).2 (conj_mem_lowerCentralSeries hy g)).trans
      ((QuotientGroup.eq_one_iff (N := N) y).2 hy).symm
  · obtain ⟨p, hp, he⟩ := exists_pure_conj h z (u := g * a) (u' := a) fun i => by
      rw [map_mul, Equiv.Perm.mul_apply, hg _ (ha i)]
    refine (QuotientGroup.eq_iff_div_mem (N := N)).2 ?_
    change g * (a * inclusion h z * a⁻¹) * g⁻¹ / (a * inclusion h z * a⁻¹) ∈ N
    rw [show g * (a * inclusion h z * a⁻¹) * g⁻¹ = g * a * inclusion h z * (g * a)⁻¹ by group, he,
      div_eq_mul_inv]
    exact conj_mul_inv_mem_lowerCentralSeries (MonoidHom.mem_ker.2 hp)
      (conj_mem_lowerCentralSeries (inclusion_mem_lowerCentralSeries h hz) a)

/-- Straight strands on the right keep the positions. -/
theorem inclusion_mem_supported (h : n ≤ l) {x : BraidGroup n} (hx : x ∈ supported k S) :
    inclusion h x ∈ supported k (S.map (Fin.castLEEmb h)) := by
  refine supported_le_of (H := (supported k _).comap (inclusion h)) ?_ ?_ hx
  · intro y hy
    exact lowerCentralSeries_succ_le_supported k _ (inclusion_mem_lowerCentralSeries h hy)
  · intro m hm a z hz ha
    have := conj_inclusion_mem_supported (hm.trans h) hz (g := inclusion h a)
      (S := S.map (Fin.castLEEmb h)) fun i =>
        Finset.mem_map.2 ⟨_, ha i, ((toPerm_inclusion_apply h a).1 _).symm⟩
    simpa [inclusion_inclusion, mul_assoc] using this

end Canon.BraidGroup

end
