/-
Khovanov homology in low quantum degrees is at least as large as the space of Lee classes of low
filtration degree.
-/
import Canon.Lemmas.Lee.LinkingHeights
import Canon.Lemmas.Lee.ThinDiagonals
import Canon.Lemmas.TopologicalFour.Lasagna.LeeBound.CanonicalCoordinate

/-!
# A lower bound for rational Khovanov homology from Lee homology

The Lee complex is filtered with Khovanov's complex as associated graded.  So if the classes of
filtration degree `p` in a height have coordinate zero at a set `S` of canonical classes of that
height, the Khovanov homology of the height in quantum degrees below `p` has dimension at least
`#S`.  Connected movies to a circle give this hypothesis.

* `TopologicalFour.LeeBound.card_le_sum_finrank_bracketHomology`
* `TopologicalFour.LeeBound.card_le_sum_finrank_homology_of_planeMovies`
-/

namespace TopologicalFour.LeeBound

open Diagram KhovanovB Module FilteredRank

/-- The rank of a map is at most the rank of its restriction to the kernel of a second map plus
the rank of that map. -/
theorem finrank_range_le_add {K Z V H : Type*} [Field K] [AddCommGroup Z] [Module K Z]
    [FiniteDimensional K Z] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup H]
    [Module K H] [FiniteDimensional K H] (A : Z →ₗ[K] V) (B : Z →ₗ[K] H) :
    finrank K (LinearMap.range A) ≤ finrank K ((LinearMap.ker B).map A) + finrank K H := by
  obtain ⟨C, hC⟩ := (LinearMap.ker B).exists_isCompl
  have h1 : finrank K C ≤ finrank K H :=
    (((Submodule.quotientEquivOfIsCompl _ C hC).symm.trans B.quotKerEquivRange).finrank_eq).trans_le
      (Submodule.finrank_le _)
  rw [LinearMap.range_eq_map, ← hC.sup_eq_top, Submodule.map_sup]
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left ((Submodule.finrank_map_le A C).trans h1) _)

variable {D : PD}

/-- The leading part of Lee's differential of a chain of degree at least `t` is Khovanov's
differential of its leading part. -/
theorem differential_lead (hD : D.IsPlanar) {t : ℤ} {z : EnhancedState D → ℚ}
    (hz : ∀ x, z x ≠ 0 → t ≤ x.qDegree) :
    differential ℚ D (lead (fun x : EnhancedState D => x.qDegree) ℚ t z) =
      lead (fun x : EnhancedState D => x.qDegree) ℚ t (leeDifferential D z) := by
  funext y
  rw [differential_apply, lead_apply, leeDifferential_apply]
  by_cases hy : y.qDegree = t
  · rw [if_pos hy]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lead_apply]
    by_cases hx : x.qDegree = t
    · rw [if_pos hx, leeIncidence_eq_incidence hD x y (by omega)]
    · rw [if_neg hx, zero_mul]
      by_contra hne
      have := hz x (left_ne_zero_of_mul (Ne.symm hne))
      rcases (degree_of_leeIncidence_ne_zero hD
        (Int.cast_ne_zero.1 (right_ne_zero_of_mul (Ne.symm hne)))).2 with h | h <;> omega
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [lead_apply]
    by_cases hx : x.qDegree = t
    · have h0 : incidence D x y = 0 := by
        by_contra hne
        have := (incidence_ne_zero hD hne).2
        omega
      rw [h0, Int.cast_zero, mul_zero]
    · rw [if_neg hx, zero_mul]

/-- **Khovanov homology bounds the Lee classes of low degree.**  If the Lee cycles of height `h`
in degrees at least `p` have coordinate zero at the alternating states in `S`, all of height `h`,
then the homology of the bracket in height `h` and degrees below `p` has dimension at least
`#S`. -/
theorem card_le_sum_finrank_bracketHomology (hD : D.IsPlanar) (h p : ℤ)
    (S : Finset {x : EnhancedState D // x.IsAlternating}) (hS : ∀ x ∈ S, x.1.height = h)
    (hvan : ∀ z : EnhancedState D → ℚ, leeDifferential D z = 0 →
      (∀ y, z y ≠ 0 → y.height = h ∧ p ≤ y.qDegree) → ∀ x ∈ S, leeCoord x.1 z = 0) :
    ∃ s : Finset ℤ, (∀ j ∈ s, j < p) ∧
      S.card ≤ ∑ j ∈ s, finrank ℚ (bracketHomology ℚ D h j) := by
  classical
  let Z : ℤ → Submodule ℚ (EnhancedState D → ℚ) := fun t =>
    LinearMap.ker (leeDifferential D) ⊓
      supported ℚ fun x : EnhancedState D => x.height = h ∧ t ≤ x.qDegree
  let A : (EnhancedState D → ℚ) →ₗ[ℚ] (S → ℚ) := LinearMap.pi fun x => leeCoord x.1.1
  have hfin : ∀ t, FiniteDimensional ℚ (bracketHomology ℚ D h t) :=
    fun t => EulerPoincare.finite_subquotient (differential ℚ D) _ _
  -- one degree
  have hstep : ∀ t, finrank ℚ ((Z t).map A) ≤
      finrank ℚ ((Z (t + 1)).map A) + finrank ℚ (bracketHomology ℚ D h t) := by
    intro t
    have hlead : ∀ z ∈ Z t, lead (fun x : EnhancedState D => x.qDegree) ℚ t z ∈
        LinearMap.ker (differential ℚ D) ⊓ bracketPiece ℚ D h t := fun z hz => by
      refine ⟨?_, fun y hy => ?_⟩
      · rw [SetLike.mem_coe, LinearMap.mem_ker, differential_lead hD fun x hx => (hz.2 x hx).2,
          LinearMap.mem_ker.1 hz.1, map_zero]
      · rw [lead_apply] at hy
        split_ifs at hy with hq
        · exact ⟨(hz.2 y hy).1, hq⟩
        · exact absurd rfl hy
    let B : Z t →ₗ[ℚ] bracketHomology ℚ D h t :=
      (Submodule.mkQ _) ∘ₗ LinearMap.codRestrict _
        (lead (fun x : EnhancedState D => x.qDegree) ℚ t ∘ₗ (Z t).subtype) fun z => hlead z z.2
    have key := finrank_range_le_add (A ∘ₗ (Z t).subtype) B
    rw [LinearMap.range_comp, Submodule.range_subtype] at key
    refine key.trans (Nat.add_le_add_right (Submodule.finrank_mono ?_) _)
    rintro _ ⟨⟨z, hz⟩, hker, rfl⟩
    obtain ⟨w, hw, hwz⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hker)
    have hwz' : differential ℚ D w = lead (fun x : EnhancedState D => x.qDegree) ℚ t z := hwz
    have hwq : ∀ x, w x ≠ 0 → t ≤ x.qDegree := fun x hx => (hw x hx).2.ge
    have hleadw : lead (fun x : EnhancedState D => x.qDegree) ℚ t w = w := by
      funext x
      rw [lead_apply]
      split_ifs with hq
      · rfl
      · exact (not_not.1 fun hne => hq (hw x hne).2).symm
    have hd : ∀ y, leeDifferential D w y ≠ 0 → y.height = h ∧ t ≤ y.qDegree := fun y hy => by
      rw [leeDifferential_apply] at hy
      obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      have hxw := hw x (left_ne_zero_of_mul hx)
      obtain ⟨e1, e2⟩ := degree_of_leeIncidence_ne_zero hD
        (Int.cast_ne_zero.1 (right_ne_zero_of_mul hx))
      refine ⟨by omega, ?_⟩
      rcases e2 with e2 | e2 <;> omega
    refine ⟨z - leeDifferential D w, ⟨?_, fun y hy => ?_⟩, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, LinearMap.mem_ker.1 hz.1,
        leeDifferential_leeDifferential_of_isPlanar hD, sub_zero]
    · have hy' : y.height = h ∧ t ≤ y.qDegree := by
        by_cases hzy : z y = 0
        · exact hd y fun h0 => hy (by simp [hzy, h0])
        · exact hz.2 y hzy
      refine ⟨hy'.1, hy'.2.lt_of_ne fun hq => hy ?_⟩
      have e := congrFun ((differential_lead hD hwq).symm.trans (by rw [hleadw, hwz'])) y
      rw [lead_apply, lead_apply, if_pos hq.symm, if_pos hq.symm] at e
      rw [Pi.sub_apply, e, sub_self]
    · funext x
      change leeCoord x.1.1 (z - leeDifferential D w) = leeCoord x.1.1 z
      rw [map_sub, sub_eq_self]
      have hb : (Submodule.Quotient.mk ⟨leeDifferential D w,
          leeDifferential_leeDifferential_of_isPlanar hD w⟩ : LeeHomology D) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
      have := leeCoordEquiv_mk hD ⟨leeDifferential D w,
        leeDifferential_leeDifferential_of_isPlanar hD w⟩ x.1
      rw [hb, map_zero] at this
      exact this.symm
  -- all degrees below `p`
  have hsum : ∀ m : ℕ, finrank ℚ ((Z (p - m)).map A) ≤
      ∑ l ∈ Finset.range m, finrank ℚ (bracketHomology ℚ D h (p - 1 - l)) := by
    intro m
    induction m with
    | zero =>
      rw [Nat.cast_zero, sub_zero, Finset.range_zero, Finset.sum_empty, Nat.le_zero]
      rw [show (Z p).map A = ⊥ from (Submodule.eq_bot_iff _).2 fun f hf => ?_, finrank_bot]
      obtain ⟨z, hz, rfl⟩ := hf
      exact funext fun x => hvan z hz.1 hz.2 x.1 x.2
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := hstep (p - (m + 1 : ℕ))
      rw [show p - ((m + 1 : ℕ) : ℤ) + 1 = p - m by push_cast; ring] at this
      refine this.trans (Nat.add_le_add ih (le_of_eq (finrank_bracketHomology_congr ℚ rfl ?_)))
      push_cast; ring
  obtain ⟨lo, hlo⟩ := (Set.finite_range fun x : EnhancedState D => x.qDegree).bddBelow
  set m := (p - lo).toNat
  refine ⟨(Finset.range m).image fun l : ℕ => p - 1 - (l : ℤ), fun j hj => ?_, ?_⟩
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hj
    omega
  rw [Finset.sum_image fun a _ b _ e => by simpa using e]
  refine le_trans (le_of_eq ?_) (hsum m)
  rw [eq_top_iff.2 (show ⊤ ≤ (Z (p - m)).map A from fun g _ => ?_), finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  refine ⟨∑ x : S, g x • leeCanonicalCycle x.1.1, Submodule.sum_mem _ fun x _ =>
    Submodule.smul_mem _ _ ⟨leeDifferential_leeCanonicalCycle hD x.1.2, fun y hy => ⟨?_, ?_⟩⟩, ?_⟩
  · exact (leeCanonicalCycle_height _ y hy).trans (hS _ x.2)
  · have : lo ≤ y.qDegree := hlo ⟨y, rfl⟩
    omega
  · funext z
    simp only [A, map_sum, map_smul, LinearMap.pi_apply,
      leeCoord_leeCanonicalCycle, smul_eq_mul]
    rw [Finset.sum_eq_single z]
    · rw [if_pos rfl, mul_one]
    · intro w _ hw
      rw [if_neg fun e => hw (Subtype.ext (Subtype.ext e)).symm, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- **The bound from connected movies.**  Let `S` be a set of alternating states of homological
degree `0`, each on the oriented state of an orientation for which some diagram of the code is
joined by a connected movie of Euler characteristic `χ > 1 - p` to a circle.  Then the rational
Khovanov homology of degree `0` in quantum degrees below `p` has dimension at least `#S`. -/
theorem card_le_sum_finrank_homology_of_planeMovies (hD : D.IsPlanar) (o : D.Orientation) (p : ℤ)
    (S : Finset {x : EnhancedState D // x.IsAlternating})
    (hS : ∀ x ∈ S, x.1.height = ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) ∧
      ∃ (o' : D.Orientation) (m : ℕ) (P : PlaneDiagram m) (M : PlaneMovie)
        (D₁ : PlaneDiagram 1), x.1.state = D.orientedState o' ∧ 0 < m ∧ D.Presents o' P ∧
          (∀ T : ∀ i, Fin (M.level i).1 → Bool,
            (∀ (i : Fin M.length) a b, (M.step i).Rel a b → T i.castSucc a = T i.succ b) →
            ∀ i a j b, T i a = T j b) ∧
          M.level 0 = ⟨m, P⟩ ∧ M.level (Fin.last M.length) = ⟨1, D₁⟩ ∧ D₁.crossings = ∅ ∧
          1 < p + M.euler) :
    ∃ s : Finset ℤ, (∀ j ∈ s, j < p) ∧
      S.card ≤ ∑ j ∈ s, finrank ℚ (homology ℚ D o 0 j) := by
  classical
  obtain ⟨s, hs, hle⟩ := card_le_sum_finrank_bracketHomology hD
    ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)
    (p + (-((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))) S (fun x hx => (hS x hx).1)
    fun z hz hsupp x hx => by
      obtain ⟨hh, o', m, P, M, D₁, hst, hm, hP, hM, h0, hN, hD₁, hp⟩ := hS x hx
      have hneg : ∀ o : D.Orientation, Finset.univ.filter (fun c => D.sign o c = -1) =
          Finset.univ.filter fun c => D.orientedState o c = true := fun o =>
        Finset.filter_congr fun c _ => by
          rw [sign_eq_ite_orientedState o c]
          cases D.orientedState o c <;> simp
      have hpos : ∀ o : D.Orientation, ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) =
          D.numCrossings - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) := fun o => by
        have hcompl : Finset.univ.filter (fun c => D.sign o c = 1) =
            (Finset.univ.filter fun c => D.sign o c = -1)ᶜ := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
            sign_eq_ite_orientedState o c]
          cases D.orientedState o c <;> simp
        rw [hcompl, Finset.card_compl, Fintype.card_fin, Nat.cast_sub]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      have hn : ((Finset.univ.filter fun c => D.sign o' c = -1).card : ℤ) =
          (Finset.univ.filter fun c => D.sign o c = -1).card := by
        rw [← hh, hneg o']
        unfold EnhancedState.height
        rw [hst]
      have hv : (Submodule.Quotient.mk ⟨z, hz⟩ : LeeHomology D) ∈ leeFiltration D o' p := by
        refine FilteredComplex.mk_mem_inducedFiltration _ _ _ ((mem_qFiltration_iff D o' p z).2
          fun y hy => ?_)
        have := (hsupp y hy).2
        rw [hpos o', hn]
        rw [hpos o] at this
        omega
      have := leeCoordEquiv_eq_zero_of_presents hD hP hm M hM h0 hN hD₁ x hst hp hv
      rwa [leeCoordEquiv_mk] at this
  refine ⟨s.image fun j => j + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
    2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ), fun j hj => ?_, ?_⟩
  · obtain ⟨j, hj', rfl⟩ := Finset.mem_image.1 hj
    have := hs j hj'
    omega
  · rw [Finset.sum_image fun a _ b _ e => by simpa using e]
    refine hle.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [finrank_homology]
    exact finrank_bracketHomology_congr ℚ (zero_add _).symm (by ring)

end TopologicalFour.LeeBound
