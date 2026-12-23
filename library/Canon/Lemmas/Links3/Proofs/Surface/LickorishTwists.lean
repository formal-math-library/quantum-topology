import Canon.Lemmas.Links3.Proofs.Surface.SymplecticAction
import Canon.Lemmas.StableMappingClass.Torelli.PushRelations
import Canon.Published3.Surface.LickorishTwists

/-!
# Lickorish's twists and the twists of the levels

The proofs on the Torelli group generate the mapping class group of a surface of genus `g` with one
boundary circle by twists `levelA k` and `levelB k` of every handle and `levelC k` between
neighbouring handles.  After the generators of the fundamental group are renamed the first two are
Lickorish's twists `twistA k` and `twistB k`.  The third one is the conjugate of Lickorish's twist
`twistC k` by the product of the twists about `b_k` and `b_{k+1}`, that is the twist about another
curve.  So the two sets of twists differ when `g` is at least two, but they generate one group.

## Main results

* `Published3.Links.LickorishTwists.stabilizerEquiv_levelA`, `stabilizerEquiv_levelB`,
  `stabilizerEquiv_levelC`: the single twists.
* `Published3.Links.LickorishTwists.closure_image_levelTwists`, `closure_lickorishTwists`: the sets
  generate one group, the whole mapping class group.
* `Published3.Links.LickorishTwists.image_levelTwists_eq_iff`: they differ from genus two on.
-/

open FreeGroup (of)
open StableMappingClass.Torelli (levelA levelB levelC levelTwists)
open StableMappingClass.Twists (chainTwist_even chainTwist_odd handleTwist_of)
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace Published3.Links.LickorishTwists

open SymplecticAction BoundaryAut

variable {g : ℕ}

/-- An element of the stabiliser of the surface word is found from its values on the generators. -/
theorem stabilizerEquiv_eq {φ : wordStabilizer g} {ψ : BoundaryAut g}
    (h : ∀ x : Fin g ⊕ Fin g, relabel g (φ.1 (of x)) = ψ.1 (of (letter x))) :
    stabilizerEquiv g φ = ψ :=
  Subtype.ext (MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => by
    obtain ⟨x, rfl⟩ := (letterEquiv g).surjective x
    exact (stabilizerEquiv_apply φ (of x)).trans (h x)))

/-- The twist `levelA` is Lickorish's twist about `a_k`. -/
theorem stabilizerEquiv_levelA (k : Fin g) : stabilizerEquiv g (levelA g k) = twistA k :=
  stabilizerEquiv_eq fun x => by
    rw [levelA, chainTwist_even, twistA, ofImages_of]
    rcases x with i | i
    · simp [letter]
    · by_cases h : i = k <;> simp [h, letter]

/-- The twist `levelB` is Lickorish's twist about `b_k`. -/
theorem stabilizerEquiv_levelB (k : Fin g) : stabilizerEquiv g (levelB g k) = twistB k :=
  stabilizerEquiv_eq fun x => by
    rw [levelB, handleTwist_of, twistB, ofImages_of]
    rcases x with i | i
    · by_cases h : i = k <;> simp [h, letter]
    · simp [letter]

/-- The values of `levelC` on the generators `a_i` and `b_i`. -/
theorem stabilizerEquiv_levelC_apply (k : Fin (g - 1)) (i : Fin g) :
    let p : Fin g := ⟨k, by omega⟩
    let q : Fin g := ⟨k + 1, by omega⟩
    let u := (of (p, (0 : Fin 2)))⁻¹ * (of (p, 1))⁻¹ * of (q, 0) * of (q, 1)
    (stabilizerEquiv g (levelC g k)).1 (of (i, 0)) =
        (if i = p then of (p, 0) * u⁻¹ else if i = q then u * of (q, 0) else of (i, 0)) ∧
      (stabilizerEquiv g (levelC g k)).1 (of (i, 1)) =
        if i = p then u * of (p, 1) else if i = q then of (q, 1) * u⁻¹ else of (i, 1) := by
  intro p q u
  have hC (x : Fin g ⊕ Fin g) := chainTwist_odd (k := p) (k' := q) rfl x
  have h (x : Fin g ⊕ Fin g) : (stabilizerEquiv g (levelC g k)).1 (of (letter x)) =
      relabel g ((levelC g k).1 (of x)) := stabilizerEquiv_apply (levelC g k) (of x)
  have ha := h (.inl i)
  have hb := h (.inr i)
  rw [levelC, show (k : ℕ) = (p : ℕ) from rfl, hC] at ha hb
  have hpq : q ≠ p := (chain_ne k).symm
  refine ⟨ha.trans ?_, hb.trans ?_⟩
  · by_cases hp : i = p
    · simp [hp, letter, u]
    · by_cases hq : i = q
      · simp [hq, hpq, letter, u]
      · simp [hp, hq, letter]
  · by_cases hp : i = p
    · simp [hp, letter, u]
    · by_cases hq : i = q
      · simp [hq, hpq, letter, u]
      · simp [hp, hq, letter]

/-- The twist `levelC` is the conjugate of Lickorish's twist about `c_k` by the product of the
twists about `b_k` and `b_{k+1}`. -/
theorem stabilizerEquiv_levelC (k : Fin (g - 1)) : stabilizerEquiv g (levelC g k) =
    twistB ⟨k, by omega⟩ * twistB ⟨k + 1, by omega⟩ * twistC k *
      (twistB ⟨k, by omega⟩ * twistB ⟨k + 1, by omega⟩)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  refine Subtype.ext (MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun ⟨i, j⟩ => ?_))
  have ha := fun i => (stabilizerEquiv_levelC_apply k i).1
  have hb := fun i => (stabilizerEquiv_levelC_apply k i).2
  have hpq := (chain_ne k).symm
  generalize hp : (⟨k, by omega⟩ : Fin g) = p at *
  generalize hq : (⟨k + 1, by omega⟩ : Fin g) = q at *
  have hB (l : Fin g) (x) : (twistB l).1 (of x) = if x = (l, 0) then of x * of (l, 1) else of x :=
    ofImages_of ..
  have hC (x) : (twistC k).1 (of x) = chainImage k (chainLoop k) x := ofImages_of ..
  change (stabilizerEquiv g (levelC g k)).1 ((twistB p).1 ((twistB q).1 (of (i, j)))) =
    (twistB p).1 ((twistB q).1 ((twistC k).1 (of (i, j))))
  simp only [chainImage, chainLoop, hp, hq] at hC
  by_cases h : i = p
  · subst h
    fin_cases j <;> simp [hB, hC, ha, hb, hpq, hpq.symm] <;> group
  · by_cases h' : i = q
    · subst h'
      fin_cases j <;> simp [hB, hC, ha, hb, hpq, hpq.symm] <;> group
    · fin_cases j <;> simp [hB, hC, ha, hb, h, h']

/-- The twists of the levels after the generators are renamed. -/
theorem image_levelTwists : stabilizerEquiv g '' levelTwists g =
    Set.range twistA ∪ Set.range twistB ∪
      Set.range fun k : Fin (g - 1) => stabilizerEquiv g (levelC g k) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨k, hk, rfl | rfl⟩ | ⟨k, hk, rfl⟩, rfl⟩
    · exact .inl (.inl ⟨_, (stabilizerEquiv_levelA ⟨k, hk⟩).symm⟩)
    · exact .inl (.inr ⟨_, (stabilizerEquiv_levelB ⟨k, hk⟩).symm⟩)
    · exact .inr ⟨⟨k, by omega⟩, rfl⟩
  · rintro _ ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩)
    · exact ⟨_, .inl ⟨k, k.2, .inl rfl⟩, stabilizerEquiv_levelA k⟩
    · exact ⟨_, .inl ⟨k, k.2, .inr rfl⟩, stabilizerEquiv_levelB k⟩
    · exact ⟨_, .inr ⟨k, by omega, rfl⟩, rfl⟩

/-- A group that contains the twists about the curves `b_k` contains both twists between two handles
or none of them. -/
private theorem levelC_mem_iff {K : Subgroup (BoundaryAut g)} (hK : ∀ k, twistB k ∈ K)
    (k : Fin (g - 1)) : stabilizerEquiv g (levelC g k) ∈ K ↔ twistC k ∈ K := by
  have h := K.mul_mem (hK ⟨k, by omega⟩) (hK ⟨k + 1, by omega⟩)
  rw [stabilizerEquiv_levelC, K.mul_mem_cancel_right (K.inv_mem h), K.mul_mem_cancel_left h]

/-- Both sets of twists generate the same group. -/
theorem closure_image_levelTwists :
    Subgroup.closure (stabilizerEquiv g '' levelTwists g) =
      Subgroup.closure (lickorishTwists g) := by
  have hB (T : Set (BoundaryAut g)) (k) :
      twistB k ∈ Subgroup.closure (Set.range twistA ∪ Set.range twistB ∪ T) :=
    Subgroup.subset_closure (.inl (.inr ⟨k, rfl⟩))
  rw [image_levelTwists, lickorishTwists]
  refine le_antisymm ((Subgroup.closure_le _).2 (Set.union_subset ?_ ?_))
    ((Subgroup.closure_le _).2 (Set.union_subset ?_ ?_))
  · exact Set.subset_union_left.trans Subgroup.subset_closure
  · rintro _ ⟨k, rfl⟩
    exact (levelC_mem_iff (hB _) k).2 (Subgroup.subset_closure (.inr ⟨k, rfl⟩))
  · exact Set.subset_union_left.trans Subgroup.subset_closure
  · rintro _ ⟨k, rfl⟩
    exact (levelC_mem_iff (hB _) k).1 (Subgroup.subset_closure (.inr ⟨k, rfl⟩))

/-- Lickorish's twists generate the mapping class group. -/
theorem closure_lickorishTwists (g : ℕ) : Subgroup.closure (lickorishTwists g) = ⊤ := by
  rw [← closure_image_levelTwists, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure,
    StableMappingClass.Torelli.closure_levelTwists]
  exact Subgroup.map_top_of_surjective _ (stabilizerEquiv g).surjective

/-- The sets of twists are equal exactly when there are no neighbouring handles. -/
theorem image_levelTwists_eq_iff :
    stabilizerEquiv g '' levelTwists g = lickorishTwists g ↔ g ≤ 1 := by
  refine ⟨fun h => not_lt.1 fun hg => ?_, fun hg => ?_⟩
  · let p : Fin g := ⟨0, by omega⟩
    let q : Fin g := ⟨1, hg⟩
    have hqp : q ≠ p := Fin.ne_of_val_ne one_ne_zero
    let f : FreeGroup (Fin g × Fin 2) →* Multiplicative ℤ :=
      FreeGroup.lift (Pi.mulSingle (q, 0) (.ofAdd 1))
    have hf (ψ) (hψ : ψ ∈ lickorishTwists g) : f (ψ.1 (of (p, 0))) = 1 := by
      have hp : f (of (p, 0)) = 1 := by simp [f, hqp.symm]
      have hb (i) : f (of (i, 1)) = 1 := by simp [f]
      obtain (⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩ := hψ
      · simp [twistA, hp]
      · simp only [twistB, ofImages_of]
        split_ifs <;> simp [hp, hb]
      · simp only [twistC, ofImages_of, chainImage]
        split_ifs <;> simp_all
    have h' := hf (stabilizerEquiv g (levelC g 0)) (h ▸ ⟨_, .inr ⟨0, hg, rfl⟩, rfl⟩)
    rw [(stabilizerEquiv_levelC_apply ⟨0, by omega⟩ p).1, if_pos rfl] at h'
    simp [f, q] at h'
  · have : IsEmpty (Fin (g - 1)) := by
      rw [Nat.sub_eq_zero_of_le hg]
      infer_instance
    simp only [image_levelTwists, lickorishTwists, Set.range_eq_empty]

end Published3.Links.LickorishTwists

end
