import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.ProductSubspace
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentCone

/-!
# Reversing the times of families of bordisms

Negating all times reverses the order of the intervals of a grid and carries families of bordisms
to families of bordisms, commuting with reindexing up to reversing the maps of indices. So it is
an involution of each space of bordisms, exchanging the first and the last end of an edge.

## Main definitions

* `Canon.Bordism.IntervalGrid.reverse`, `Canon.Bordism.reverseTimes`
* `Canon.Bordism.BordismFamilyOfDim.reverse`, `Canon.Bordism.reverseMap`

## Main results

* `Canon.Bordism.BordismFamilyOfDim.reverse_reverse`
* `Canon.Bordism.BordismFamilyOfDim.reverse_reindex`
-/

open CategoryTheory Opposite Set

namespace Canon.Bordism

variable {D n m m' l : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- The intervals negated, in reversed order. -/
def IntervalFamily.reverse {k : ℕ} (I : IntervalFamily k l) : IntervalFamily k l where
  lo j s := -I.hi j.rev s
  hi j s := -I.lo j.rev s
  continuous_lo _ := (I.continuous_hi _).neg
  continuous_hi _ := (I.continuous_lo _).neg
  lo_lt_hi _ s := neg_lt_neg (I.lo_lt_hi _ s)
  monotone_lo s _ _ h := neg_le_neg (I.monotone_hi s (Fin.rev_le_rev.2 h))
  monotone_hi s _ _ h := neg_le_neg (I.monotone_lo s (Fin.rev_le_rev.2 h))

/-- A grid with all times reversed. -/
def IntervalGrid.reverse (I : IntervalGrid k l) : IntervalGrid k l := fun i ↦ (I i).reverse

/-- Reversing a grid twice gives it back. -/
theorem IntervalGrid.reverse_reverse (I : IntervalGrid k l) : I.reverse.reverse = I := by
  funext i
  ext j s <;> simp [IntervalGrid.reverse, IntervalFamily.reverse]

/-- Reversal turns reindexing into reindexing by the mirrored maps. -/
theorem IntervalGrid.reverse_reindex (I : IntervalGrid k b.len)
    {g g' : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)} (h : ∀ i x, g' i x.rev = (g i x).rev)
    (f : a ⟶ b) : (I.reindex g f).reverse = I.reverse.reindex g' f := by
  have h' : ∀ i x, g i x.rev = (g' i x).rev := fun i x ↦ by
    rw [← Fin.rev_rev (g i x.rev), ← h i x.rev, Fin.rev_rev]
  funext i
  ext j s <;> simp [IntervalGrid.reverse, IntervalGrid.reindex, IntervalFamily.reverse,
    IntervalFamily.reindex, h']

/-- The negation of all times, linear on the ambient space. -/
def negTimes (n : ℕ) : Ambient n →L[ℝ] Ambient n :=
  (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ)).prod
    (-ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ))

/-- The times are negated and the coordinates kept. -/
theorem negTimes_apply (e : Ambient n) : negTimes n e = (e.1, -e.2) := rfl

/-- Negating the times twice gives the point back. -/
theorem negTimes_negTimes (e : Ambient n) : negTimes n (negTimes n e) = e := by
  simp [negTimes_apply]

/-- The negation of all times on points. -/
def reverseTimes (n l : ℕ) : Point n l ≃ₜ Point n l where
  toFun p := (negTimes n p.1, p.2)
  invFun p := (negTimes n p.1, p.2)
  left_inv p := Prod.ext (negTimes_negTimes p.1) rfl
  right_inv p := Prod.ext (negTimes_negTimes p.1) rfl

/-- Reversing a point twice gives it back. -/
theorem reverseTimes_reverseTimes (p : Point n l) : reverseTimes n l (reverseTimes n l p) = p :=
  (reverseTimes n l).left_inv p

/-- A reversed point lies in the box of the reversed grid exactly if the point lies in the box. -/
theorem timeParam_reverseTimes_mem_box (I : IntervalGrid k l) (p : Point n l) :
    timeParam (reverseTimes n l p) ∈ I.reverse.box ↔ timeParam p ∈ I.box := by
  refine forall_congr' fun i ↦ ?_
  show -p.1.2 i ∈ Ioo (-(I i).hi _ p.2) (-(I i).lo _ p.2) ↔ _
  rw [Fin.rev_zero, Fin.rev_last, mem_Ioo, neg_lt_neg_iff, neg_lt_neg_iff]
  exact and_comm

variable {I : IntervalGrid k l} {M : Set (Point n l)}

/-- A point lies in a reversed set exactly if its reversal lies in the set. -/
theorem mem_image_reverseTimes {p : Point n l} :
    p ∈ reverseTimes n l '' M ↔ reverseTimes n l p ∈ M :=
  ⟨fun ⟨q, hq, h⟩ ↦ by rwa [← h, reverseTimes_reverseTimes],
    fun h ↦ ⟨_, h, reverseTimes_reverseTimes p⟩⟩

/-- Negating times carries families of bordisms to families of bordisms. -/
theorem IsBordismFamilyOfDim.image_reverseTimes (hM : IsBordismFamilyOfDim D I M) :
    IsBordismFamilyOfDim D I.reverse (reverseTimes n l '' M) := by
  have hbox := fun p ↦ timeParam_reverseTimes_mem_box I p
  refine
    .intro (mem_box := ?_)
      (exists_chart := ?_)
      (isClosed := ?_)
      (proper := ?_)
      (bounded := ?_)
      (submersive := ?_)
  · rintro _ ⟨p, hp, rfl⟩
    exact (hbox p).2 (hM.mem_box p hp)
  · obtain ⟨N, hN, hfam⟩ := hM.exists_chart
    let ι : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
      (ContinuousLinearMap.fst ℝ _ _).prod (-ContinuousLinearMap.snd ℝ _ _)
    have key : ∀ q, inclPoint (n := n) (l := l) N (Prod.map ι id q) =
        reverseTimes n l (inclPoint N q) := fun q ↦ by
      simp [ι, inclPoint, reverseTimes, negTimes_apply]
    refine ⟨N, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ j hj
      exact hN p hp j hj
    convert hfam.image_of_retraction ι ι (fun e ↦ by simp [ι]) using 1
    ext q
    rw [mem_preimage, mem_image_reverseTimes, ← key]
    exact ⟨fun h ↦ ⟨_, h, Prod.ext (by simp [ι]) rfl⟩, fun ⟨q', h, hq'⟩ ↦ by
      rw [← hq', key, key, reverseTimes_reverseTimes]
      exact h⟩
  · intro p hp hpb
    rw [← (reverseTimes n l).image_closure] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q, hM.isClosed q hq ((hbox q).1 hpb), rfl⟩
  · intro K hK hKI
    let φ : (Fin n → ℝ) × TopologicalSimplex l → (Fin n → ℝ) × TopologicalSimplex l :=
      fun x ↦ (-x.1, x.2)
    have hφ : Continuous φ := continuous_fst.neg.prodMk continuous_snd
    have hK' : φ '' K ⊆ I.box := by
      rintro _ ⟨x, hx, rfl⟩
      refine (hbox ((0, -x.1), x.2)).1 ?_
      simpa [reverseTimes, negTimes_apply, timeParam] using hKI hx
    convert (hM.proper _ (hK.image hφ) hK').image (reverseTimes n l).continuous using 1
    ext p
    simp only [mem_inter_iff, mem_image_reverseTimes, mem_preimage]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨_, h, by
      simp [φ, timeParam, reverseTimes, negTimes_apply]⟩, fun ⟨x, hx, h⟩ ↦ ?_⟩
    convert hx
    simp only [φ, timeParam, reverseTimes, negTimes_apply, Homeomorph.homeomorph_mk_coe,
      Equiv.coe_fn_mk, Prod.ext_iff, neg_inj] at h
    exact Prod.ext h.1.symm h.2.symm
  · refine hM.bounded.subset ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩ i j hij w
    obtain ⟨e, he, hew⟩ := hM.submersive p hp i j.rev
      ⟨neg_le_neg_iff.1 hij.2, neg_le_neg_iff.1 hij.1⟩ (-w)
    have hmaps : MapsTo (negTimes n) (fibre M p.2) (fibre (reverseTimes n l '' M) p.2) :=
      fun x hx ↦ ⟨(x, p.2), hx, rfl⟩
    refine ⟨negTimes n e, ?_, fun i' hi' ↦ by simp [negTimes_apply, hew i' hi']⟩
    exact (Submodule.map_span_le (negTimes n).toLinearMap _ _).2
      (fun y hy ↦ Submodule.subset_span (mapsTo_tangentConeAt (negTimes n) hmaps p.1 hy))
      ⟨e, he, rfl⟩

namespace BordismFamilyOfDim

/-- A family with all times reversed. -/
def reverse (v : BordismFamilyOfDim D n m k l) : BordismFamilyOfDim D n m k l where
  intervals := v.intervals.reverse
  part β := reverseTimes n l '' v.part β
  isBordismFamily β := (v.isBordismFamily β).image_reverseTimes
  disjoint _ _ hne := disjoint_image_of_injective (reverseTimes n l).injective (v.disjoint hne)

/-- Reversing a family twice gives it back. -/
theorem reverse_reverse (v : BordismFamilyOfDim D n m k l) : v.reverse.reverse = v :=
  BordismFamilyOfDim.ext v.intervals.reverse_reverse (funext fun β ↦ Set.ext fun p ↦
    mem_image_reverseTimes.trans (mem_image_reverseTimes.trans
      (by rw [reverseTimes_reverseTimes])))

/-- Reversal commutes with reindexing, with mirrored maps of indices. -/
theorem reverse_reindex (v : BordismFamilyOfDim D n m k b.len) (φ : Fin m → Option (Fin m'))
    {g g' : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)} (h : ∀ i x, g' i x.rev = (g i x).rev)
    (f : a ⟶ b) : (v.reindex φ g f).reverse = v.reverse.reindex φ g' f := by
  have hI := v.intervals.reverse_reindex h f
  refine BordismFamilyOfDim.ext hI (funext fun β' ↦ Set.ext fun p ↦ ?_)
  refine mem_image_reverseTimes.trans (and_congr ?_ (exists_congr fun β ↦ and_congr_right fun _ ↦
    (mem_image_reverseTimes (p := ((p.1, TopologicalSimplex.map f p.2) : Point n b.len))).symm))
  rw [← timeParam_reverseTimes_mem_box, reverseTimes_reverseTimes, hI]
  rfl

/-- Reversal keeps a family a product. -/
theorem IsProductOver.reverse {R : Fin m → Set (ℕ → ℝ)} {v : BordismFamilyOfDim D n m k l}
    (h : v.IsProductOver R) : v.reverse.IsProductOver R := fun β ↦ Set.ext fun p ↦ by
  refine mem_image_reverseTimes.trans ?_
  rw [h β]
  refine and_congr_left' ?_
  rw [← timeParam_reverseTimes_mem_box, reverseTimes_reverseTimes]
  rfl

end BordismFamilyOfDim

/-- Reversing times, on a space of bordisms. -/
def reverseMap (D : ℕ) (A : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    (PBordOfDim D n).obj A ⟶ (PBordOfDim D n).obj A where
  app _ := ↾fun v ↦ BordismFamilyOfDim.reverse v
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun v ↦
    BordismFamilyOfDim.reverse_reindex v some (fun _ _ ↦ rfl) f.unop

/-- Reversing twice is the identity of the space of bordisms. -/
@[simp]
theorem reverseMap_comp_self (D : ℕ) (A : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    reverseMap D A ≫ reverseMap D A = 𝟙 _ :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun v ↦
    BordismFamilyOfDim.reverse_reverse v)

/-- Reversal keeps the subcomplex of products. -/
theorem reverseMap_mem_productSubcomplex {A : SegalGamma × (MultiSimplex n)ᵒᵖ}
    {R : Fin A.1.card → Set (ℕ → ℝ)} {L : SimplexCategoryᵒᵖ}
    {v : ((PBordOfDim D n).obj A).obj L} (h : v ∈ (productSubcomplex D A R).obj L) :
    (reverseMap D A).app L v ∈ (productSubcomplex D A R).obj L :=
  BordismFamilyOfDim.IsProductOver.reverse h

end Canon.Bordism
