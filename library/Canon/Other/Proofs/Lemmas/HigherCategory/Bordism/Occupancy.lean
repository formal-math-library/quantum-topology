import Canon.Other.Proofs.HigherCategory.Bordism.PBordOfDim
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimeProjection
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IdempotentCategory
import Mathlib.Data.ZMod.Basic

/-!
# Which parts of a bordism are occupied

A part of a family of bordisms in one direction either meets every fibre between the midpoints of
two of its intervals or none. Recording which of these pieces are non-empty is a map from
bordisms of any dimension in one direction to the category of idempotents of the monoid of truth
values under "or".

## Main definitions

* `Canon.Bordism.occupancy`.

## Main results

* `Canon.Bordism.exists_mem_time_eq`: inside one interval a part meets all times or none.
-/

open CategoryTheory Opposite Set Filter
open scoped Topology

namespace Canon.Bordism

open IdempotentDuals

variable {D k l m : ℕ}

/-- The midpoint of an interval. -/
noncomputable def IntervalFamily.mid (I : IntervalFamily k l) (i : Fin (k + 1))
    (s : TopologicalSimplex l) : ℝ :=
  (I.lo i s + I.hi i s) / 2

namespace IntervalFamily

variable (I : IntervalFamily k l)

theorem continuous_mid (i : Fin (k + 1)) : Continuous (I.mid i) :=
  ((I.continuous_lo i).add (I.continuous_hi i)).div_const 2

theorem monotone_mid (s : TopologicalSimplex l) : Monotone fun i ↦ I.mid i s := fun i j h ↦ by
  have h₁ := I.monotone_lo s h
  have h₂ := I.monotone_hi s h
  simp only [mid] at h₁ h₂ ⊢
  linarith

theorem mid_mem_Ioo (i : Fin (k + 1)) (s : TopologicalSimplex l) :
    I.mid i s ∈ Ioo (I.lo i s) (I.hi i s) := by
  have := I.lo_lt_hi i s
  simp only [mid, mem_Ioo]
  constructor <;> linarith

end IntervalFamily

variable {k : Fin 1 → ℕ}

/-- The parameters over which a proper part has a point between the midpoints of two intervals
form a closed set. -/
theorem isClosed_setOf_between {M : Set (Point 1 l)} {G : IntervalGrid k l}
    (hM : ∀ K, IsCompact K → K ⊆ G.box → IsCompact (M ∩ timeParam ⁻¹' K))
    {i j : Fin (k 0 + 1)} (hij : i ≤ j) :
    IsClosed {t | ∃ p ∈ M, p.2 = t ∧ p.1.2 0 ∈ Icc ((G 0).mid i t) ((G 0).mid j t)} := by
  have : CompactSpace (TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  set I := G 0
  let c : TopologicalSimplex l × ℝ → (Fin 1 → ℝ) × TopologicalSimplex l := fun x ↦
    (fun _ ↦ (1 - x.2) * I.mid i x.1 + x.2 * I.mid j x.1, x.1)
  have hi := I.continuous_mid i
  have hj := I.continuous_mid j
  have hc : Continuous c := by fun_prop
  have hbox : c '' (univ ×ˢ Icc 0 1) ⊆ G.box := by
    rintro _ ⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩ a
    obtain rfl : a = 0 := Subsingleton.elim _ _
    have h₁ : I.mid i t ≤ I.mid j t := I.monotone_mid t hij
    have h₂ := (I.mid_mem_Ioo i t).1
    have h₃ := (I.mid_mem_Ioo j t).2
    have h₄ := I.monotone_lo t (Fin.zero_le i)
    have h₅ := I.monotone_hi t (Fin.le_last j)
    have e₁ : 0 ≤ r * (I.mid j t - I.mid i t) := mul_nonneg hr.1 (sub_nonneg.2 h₁)
    have e₂ : 0 ≤ (1 - r) * (I.mid j t - I.mid i t) :=
      mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 h₁)
    refine ⟨?_, ?_⟩
    · show I.lo 0 t < (1 - r) * I.mid i t + r * I.mid j t
      simp only at h₄
      linarith
    · show (1 - r) * I.mid i t + r * I.mid j t < I.hi (Fin.last _) t
      simp only at h₅
      linarith
  have hK : IsCompact (c '' (univ ×ˢ Icc 0 1)) :=
    (isCompact_univ.prod isCompact_Icc).image hc
  convert ((hM _ hK hbox).image continuous_snd).isClosed using 1
  ext t
  constructor
  · rintro ⟨p, hp, rfl, hp₁, hp₂⟩
    have hle : I.mid i p.2 ≤ I.mid j p.2 := hp₁.trans hp₂
    refine ⟨p, ⟨hp, ⟨(p.2, (p.1.2 0 - I.mid i p.2) / (I.mid j p.2 - I.mid i p.2)),
      ⟨mem_univ _, ?_⟩, ?_⟩⟩, rfl⟩
    · exact ⟨div_nonneg (sub_nonneg.2 hp₁) (sub_nonneg.2 hle),
        div_le_one_of_le₀ (by linarith) (sub_nonneg.2 hle)⟩
    · refine Prod.ext (funext fun a ↦ ?_) rfl
      obtain rfl : a = 0 := Subsingleton.elim _ _
      show _ = p.1.2 0
      rcases eq_or_ne (I.mid j p.2) (I.mid i p.2) with h | h
      · simp only [c, h, sub_self, div_zero]
        linarith
      · simp only [c]
        field_simp [sub_ne_zero.2 h]
        ring
  · rintro ⟨p, ⟨hp, ⟨u, r⟩, ⟨-, hr⟩, hpe⟩, rfl⟩
    obtain rfl : u = p.2 := congrArg Prod.snd hpe
    have ht : (1 - r) * I.mid i p.2 + r * I.mid j p.2 = p.1.2 0 :=
      congrFun (congrArg Prod.fst hpe) 0
    have h₁ : I.mid i p.2 ≤ I.mid j p.2 := I.monotone_mid p.2 hij
    have e₁ : 0 ≤ r * (I.mid j p.2 - I.mid i p.2) := mul_nonneg hr.1 (sub_nonneg.2 h₁)
    have e₂ : 0 ≤ (1 - r) * (I.mid j p.2 - I.mid i p.2) :=
      mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 h₁)
    exact ⟨p, hp, rfl, by linarith, by linarith⟩

/-- Some point of the part `β` has its time between the midpoints of two intervals. -/
def IsOccupied (σ : BordismFamilyOfDim D 1 m k l) (β : Fin m) (i j : Fin (k 0 + 1))
    (s : TopologicalSimplex l) : Prop :=
  ∃ p ∈ σ.part β, p.2 = s ∧ p.1.2 0 ∈ Icc ((σ.intervals 0).mid i s) ((σ.intervals 0).mid j s)

/-- Whether a part is occupied between two midpoints does not depend on the parameter. -/
theorem IsOccupied.of_one (σ : BordismFamilyOfDim D 1 m k l) {β : Fin m}
    {i j : Fin (k 0 + 1)} (hij : i ≤ j) {s₀ : TopologicalSimplex l} (h₀ : IsOccupied σ β i j s₀)
    (s : TopologicalSimplex l) : IsOccupied σ β i j s := by
  have : PreconnectedSpace (TopologicalSimplex l) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  have hM := σ.isBordismFamily β
  set I := σ.intervals 0
  suffices hS : IsClopen {t | IsOccupied σ β i j t} by
    exact eq_univ_iff_forall.1 (hS.eq_univ ⟨s₀, h₀⟩) s
  refine ⟨?_, isOpen_iff_mem_nhds.2 ?_⟩
  · exact isClosed_setOf_between hM.proper hij
  · rintro t ⟨p, hp, rfl, hp₁, hp₂⟩
    obtain ⟨N, hN, hfam⟩ := hM.exists_chart
    have hend : ∀ a, p.1.2 0 = I.mid a p.2 → ∀ᶠ t in 𝓝 p.2, ∃ q ∈ σ.part β,
        q.2 = t ∧ q.1.2 0 = I.mid a t := by
      intro a ha
      have hsurj : ∀ w : Fin 1 → ℝ, ∃ v ∈ verticalTangent (σ.part β) p, v.2 = w := fun w ↦ by
        obtain ⟨v, hv, hvw⟩ := hM.submersive p hp 0 a
          (ha ▸ Ioo_subset_Icc_self (I.mid_mem_Ioo a p.2)) w
        exact ⟨v, hv, funext fun b ↦ hvw b (Fin.zero_le b)⟩
      have himg := hfam.image_timeParam_mem_nhds hN hp hsurj univ_mem
      have hcont : Continuous fun t ↦ ((fun _ ↦ I.mid a t : Fin 1 → ℝ), t) := by
        have := I.continuous_mid a
        fun_prop
      have e : timeParam p = ((fun _ ↦ I.mid a p.2 : Fin 1 → ℝ), p.2) :=
        Prod.ext (funext fun b ↦ by rw [Subsingleton.elim b 0]; exact ha) rfl
      filter_upwards [hcont.continuousAt (x := p.2) (e ▸ himg)] with t ⟨q, ⟨_, hq⟩, hqe⟩
      exact ⟨q, hq, congrArg Prod.snd hqe, congrFun (congrArg Prod.fst hqe) 0⟩
    rcases hp₁.eq_or_lt with h₁ | h₁
    · filter_upwards [hend i h₁.symm] with t ⟨q, hq, he, hqt⟩
      exact ⟨q, hq, he, hqt.ge, hqt.trans_le (I.monotone_mid t hij)⟩
    rcases hp₂.eq_or_lt with h₂ | h₂
    · filter_upwards [hend j h₂] with t ⟨q, hq, he, hqt⟩
      exact ⟨q, hq, he, (I.monotone_mid t hij).trans hqt.ge, hqt.le⟩
    · have hW : ∀ᶠ q in 𝓝 p, I.mid i q.2 < q.1.2 0 ∧ q.1.2 0 < I.mid j q.2 := by
        have hi := I.continuous_mid i
        have hj := I.continuous_mid j
        have ht : Continuous fun q : Point 1 l ↦ q.1.2 0 := by fun_prop
        exact ((hi.comp continuous_snd).continuousAt.eventually_lt ht.continuousAt h₁).and
          (ht.continuousAt.eventually_lt (hj.comp continuous_snd).continuousAt h₂)
      filter_upwards [hfam.image_snd_mem_nhds hN hp hW] with t ⟨q, ⟨⟨hq₁, hq₂⟩, hq⟩, hqt⟩
      subst hqt
      exact ⟨q, hq, rfl, hq₁.le, hq₂.le⟩

/-- Inside one interval a part meets all times or none. -/
theorem exists_mem_time_eq (σ : BordismFamilyOfDim D 1 m k l) {β : Fin m} {p : Point 1 l}
    (hp : p ∈ σ.part β) (a : Fin (k 0 + 1)) {c : ℝ}
    (hpa : p.1.2 0 ∈ Ioo ((σ.intervals 0).lo a p.2) ((σ.intervals 0).hi a p.2))
    (hc : c ∈ Ioo ((σ.intervals 0).lo a p.2) ((σ.intervals 0).hi a p.2)) :
    ∃ q ∈ σ.part β, q.2 = p.2 ∧ q.1.2 0 = c := by
  have hM := σ.isBordismFamily β
  set I := σ.intervals 0
  let A := uIcc (p.1.2 0) c
  have hA : A ⊆ Ioo (I.lo a p.2) (I.hi a p.2) := ordConnected_Ioo.uIcc_subset hpa hc
  have : PreconnectedSpace A := Subtype.preconnectedSpace isPreconnected_uIcc
  suffices hS : IsClopen {u : A | ∃ q ∈ σ.part β, q.2 = p.2 ∧ q.1.2 0 = u.1} by
    exact eq_univ_iff_forall.1 (hS.eq_univ ⟨⟨_, left_mem_uIcc⟩, p, hp, rfl, rfl⟩)
      ⟨c, right_mem_uIcc⟩
  let e : ℝ → (Fin 1 → ℝ) × TopologicalSimplex l := fun u ↦ (fun _ ↦ u, p.2)
  have he : Continuous e := by fun_prop
  refine ⟨?_, isOpen_iff_mem_nhds.2 ?_⟩
  · have hbox : e '' A ⊆ σ.intervals.box := by
      rintro _ ⟨u, hu, rfl⟩ b
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact ⟨(I.monotone_lo p.2 (Fin.zero_le a)).trans_lt (hA hu).1,
        (hA hu).2.trans_le (I.monotone_hi p.2 (Fin.le_last a))⟩
    convert ((hM.proper _ (isCompact_uIcc.image he) hbox).image
      (by fun_prop : Continuous fun q : Point 1 l ↦ q.1.2 0)).isClosed.preimage
        (continuous_subtype_val : Continuous (Subtype.val : A → ℝ)) using 1
    ext u
    constructor
    · rintro ⟨q, hq, hqp, hqu⟩
      refine ⟨q, ⟨hq, u.1, u.2, Prod.ext (funext fun b ↦ ?_) hqp.symm⟩, hqu⟩
      rw [Subsingleton.elim b 0]
      exact hqu.symm
    · rintro ⟨q, ⟨hq, v, -, hv⟩, hqu⟩
      exact ⟨q, hq, (congrArg Prod.snd hv).symm, hqu⟩
  · rintro u ⟨q, hq, hqp, hqu⟩
    obtain ⟨N, hN, hfam⟩ := hM.exists_chart
    have hsurj : ∀ w : Fin 1 → ℝ, ∃ v ∈ verticalTangent (σ.part β) q, v.2 = w := fun w ↦ by
      obtain ⟨v, hv, hvw⟩ := hM.submersive q hq 0 a
        (by rw [hqp, hqu]; exact Ioo_subset_Icc_self (hA u.2)) w
      exact ⟨v, hv, funext fun b ↦ hvw b (Fin.zero_le b)⟩
    have himg := hfam.image_timeParam_mem_nhds hN hq hsurj univ_mem
    have h₀ : timeParam q = e u.1 :=
      Prod.ext (funext fun b ↦ by rw [Subsingleton.elim b 0]; exact hqu) hqp
    filter_upwards [(he.comp continuous_subtype_val).continuousAt (x := u) (h₀ ▸ himg)] with v
      ⟨r, ⟨_, hr⟩, hrv⟩
    exact ⟨r, hr, (congrArg Prod.snd hrv :), congrFun (congrArg Prod.fst hrv) 0⟩

/-- The element of the monoid of truth values under "or". -/
noncomputable def truth (P : Prop) : Additive (ZMod 2) :=
  haveI := Classical.propDecidable P
  if P then Additive.ofMul 0 else 0

theorem truth_add (P Q : Prop) : truth P + truth Q = truth (P ∨ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp only [truth, hP, hQ, if_true, if_false, or_self,
    or_false, or_true, add_zero, zero_add]
  decide

theorem truth_false : truth False = 0 := if_neg not_false

theorem truth_congr {P Q : Prop} (h : P ↔ Q) : truth P = truth Q := congrArg truth (propext h)

theorem sum_truth {ι : Type*} (s : Finset ι) (P : ι → Prop) :
    ∑ i ∈ s, truth (P i) = truth (∃ i ∈ s, P i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using truth_false.symm
  | cons a s h ih => rw [Finset.sum_cons, ih, truth_add]; exact truth_congr (by simp)

/-- Which pieces of a part are occupied, as a chain of idempotents. -/
noncomputable def occupiedChain (σ : BordismFamilyOfDim D 1 m k l) (β : Fin m) :
    chains (Additive (ZMod 2)) (k 0) :=
  ⟨fun q ↦ truth (∃ s, IsOccupied σ β q.1.1 q.1.2 s), fun i j r h h' ↦ by
    rw [truth_add]
    refine truth_congr ⟨?_, ?_⟩
    · rintro (⟨s, p, hp, he, h₁, h₂⟩ | ⟨s, p, hp, he, h₁, h₂⟩)
      · exact ⟨s, p, hp, he, h₁, h₂.trans ((σ.intervals 0).monotone_mid s h')⟩
      · exact ⟨s, p, hp, he, ((σ.intervals 0).monotone_mid s h).trans h₁, h₂⟩
    · rintro ⟨s, p, hp, he, h₁, h₂⟩
      rcases le_total (p.1.2 0) ((σ.intervals 0).mid j s) with hj | hj
      · exact Or.inl ⟨s, p, hp, he, h₁, hj⟩
      · exact Or.inr ⟨s, p, hp, he, hj, h₂⟩⟩

/-- Occupation is natural in the labels, the intervals and the parameters. -/
theorem occupiedChain_reindex {a b : SimplexCategory} {m' : ℕ} {k' : Fin 1 → ℕ}
    (σ : BordismFamilyOfDim D 1 m k b.len) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) (β' : Fin m')
    (q : {q : Fin (k' 0 + 1) × Fin (k' 0 + 1) // q.1 ≤ q.2}) :
    (occupiedChain (σ.reindex φ g f) β').1 q = ∑ β, if φ β = some β' then
      (occupiedChain σ β).1 ⟨(g 0 q.1.1, g 0 q.1.2), (g 0).monotone q.2⟩ else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Eq.trans ?_ (sum_truth _ _).symm
  refine truth_congr ⟨?_, ?_⟩
  · rintro ⟨s, p, ⟨-, β, hβ, hp⟩, rfl, h⟩
    exact ⟨β, by simpa using hβ, _, _, hp, rfl, h⟩
  · rintro ⟨β, hβ, s₀, h₀⟩
    obtain ⟨t⟩ : Nonempty (TopologicalSimplex a.len) := inferInstance
    obtain ⟨p, hp, he, h⟩ := h₀.of_one σ ((g 0).monotone q.2) (TopologicalSimplex.map f t)
    refine ⟨t, (p.1, t), ⟨fun i ↦ ?_, β, by simpa using hβ, ?_⟩, rfl, h⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      let I := (σ.reindex φ g f).intervals 0
      exact ⟨(I.monotone_lo t (Fin.zero_le q.1.1)).trans_lt
          ((I.mid_mem_Ioo q.1.1 t).1.trans_le h.1),
        (h.2.trans_lt (I.mid_mem_Ioo q.1.2 t).2).trans_le (I.monotone_hi t (Fin.le_last _))⟩
    · exact he ▸ hp

/-- Recording the occupied pieces, as a map out of bordisms. -/
noncomputable def occupancy (D : ℕ) : PBordOfDim D 1 ⟶ gammaSpace (Additive (ZMod 2)) 0 where
  app p := { app := fun L ↦ ↾fun σ β ↦ occupiedChain σ β
             naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ funext fun β ↦
               Subtype.ext (funext fun q ↦ (occupiedChain_reindex σ some
                 (fun _ ↦ OrderHom.id) f.unop β q).trans (by simp; rfl)) }
  naturality p p' u := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    funext fun β ↦ Subtype.ext (funext fun q ↦ by
      refine (occupiedChain_reindex σ u.1.toFun (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _)
        β q).trans ?_
      let e : chains (Additive (ZMod 2)) (p'.2.unop 0).len →+ Additive (ZMod 2) :=
        { toFun := fun w ↦ w.1 q, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      exact (map_fibreSum e u.1 (fun r ↦ restrict (u.2.unop 0) (occupiedChain σ r)) β).symm))

/-- The category of truth values is a symmetric monoidal complete Segal space. -/
theorem isSymmetricMonoidalComplete_truth :
    (gammaSpace (Additive (ZMod 2)) 0).IsSymmetricMonoidalCompleteNFoldSegalSpace :=
  isSymmetricMonoidalComplete_gammaSpace (by decide)

end Canon.Bordism
