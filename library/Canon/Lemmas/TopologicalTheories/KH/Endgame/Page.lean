/-
Cancelling the vertices of a filtered complex of vector spaces of any dimension.
-/
import Canon.Lemmas.TopologicalTheories.KH.Endgame.KillVariables
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection

/-!
# Cancelling the vertices of a filtered complex

Let vector spaces of any dimension sit at finitely many indices with heights and let the blocks
of a square-zero map strictly raise the height off the diagonal.  Given maps of the cycles of
every diagonal block onto spaces, with the boundaries as kernels, the complex has the homology of
a map on the product of these spaces that strictly raises the height, whose part of height one is
induced by the blocks.  Nothing is finite-dimensional or graded.

## Main results

* `FarTopology.KH.exists_reduced_differential`: the smaller complex.
-/

namespace FarTopology.KH

variable {K : Type*} [Field K] {S : Type*} [Fintype S] (ht : S → ℕ) {V E : S → Type*}
  [∀ s, AddCommGroup (V s)] [∀ s, Module K (V s)] [∀ s, AddCommGroup (E s)] [∀ s, Module K (E s)]

/-- The map of a family of blocks. -/
def blockMap (d : ∀ s t, V s →ₗ[K] V t) : (∀ s, V s) →ₗ[K] (∀ s, V s) :=
  LinearMap.pi fun t => ∑ s, d s t ∘ₗ LinearMap.proj s

omit ht in
/-- The value of `blockMap`. -/
theorem blockMap_apply (d : ∀ s t, V s →ₗ[K] V t) (v : ∀ s, V s) (t : S) :
    blockMap d v t = ∑ s, d s t (v s) := by
  simp [blockMap]

/-- **The smaller complex.** -/
theorem exists_reduced_differential [DecidableEq S] (d : ∀ s t, V s →ₗ[K] V t)
    (hup : ∀ s t, s ≠ t → ¬ ht s < ht t → d s t = 0)
    (hD : ∀ v, blockMap d (blockMap d v) = 0)
    (Ψ : ∀ s, LinearMap.ker (d s s) →ₗ[K] E s) (hΨ : ∀ s, Function.Surjective (Ψ s))
    (hker : ∀ s (z : LinearMap.ker (d s s)),
      Ψ s z = 0 ↔ (z : V s) ∈ LinearMap.range (d s s)) :
    ∃ δ : (∀ s, E s) →ₗ[K] (∀ s, E s), (∀ e, δ (δ e) = 0) ∧
      (∀ s t, ht t ≤ ht s → ∀ e, δ (Pi.single s e) t = 0) ∧
      (∀ s t, ht t = ht s + 1 → ∀ z : LinearMap.ker (d s s),
        ∃ h : d s t z ∈ LinearMap.ker (d t t),
          δ (Pi.single s (Ψ s z)) t = Ψ t ⟨d s t z, h⟩) ∧
      Nonempty (Homology (blockMap d) ≃ₗ[K] Homology δ) := by
  classical
  set D := blockMap d with hDdef
  have hdiag : ∀ (v : ∀ s, V s) (t : S), (∀ s, ht s < ht t → v s = 0) → D v t = d t t (v t) :=
    fun v t hv => by
      rw [blockMap_apply, Fintype.sum_eq_single t fun s hs => ?_]
      by_cases h : ht s < ht t
      · rw [hv s h, map_zero]
      · rw [hup s t hs h, LinearMap.zero_apply]
  have hdd : ∀ t (x : V t), d t t (d t t x) = 0 := fun t x => by
    have hs : ∀ s, ht s < ht t → (Pi.single t x : ∀ s, V s) s = 0 := fun s h =>
      Pi.single_eq_of_ne (fun e => absurd (e ▸ h) (lt_irrefl _)) _
    have hs' : ∀ s, ht s < ht t → D (Pi.single t x) s = 0 := fun s h => by
      rw [hdiag _ s fun r hr => hs r (hr.trans h), hs s h, map_zero]
    have := congrFun (hD (Pi.single t x)) t
    rwa [hdiag _ t hs', hdiag _ t hs, Pi.single_eq_same] at this
  -- complements of the cycles and representatives of the classes
  choose C hC using fun s => Submodule.exists_isCompl (LinearMap.ker (d s s))
  choose σ hσ using fun s => (Ψ s).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (hΨ s))
  have hσ' : ∀ s e, Ψ s (σ s e) = e := fun s => LinearMap.congr_fun (hσ s)
  have hcyc : ∀ s (c : C s), d s s c = 0 → (c : V s) = 0 := fun s c hc =>
    (Submodule.disjoint_def.1 (hC s).disjoint) c hc c.2
  let ι : (∀ s, E s) →ₗ[K] (∀ s, V s) :=
    LinearMap.pi fun s => (LinearMap.ker (d s s)).subtype ∘ₗ σ s ∘ₗ LinearMap.proj s
  let κ : (∀ s, C s) →ₗ[K] (∀ s, V s) :=
    LinearMap.pi fun s => (C s).subtype ∘ₗ LinearMap.proj s
  let Θ : ((∀ s, E s) × ((∀ s, C s) × (∀ s, C s))) →ₗ[K] (∀ s, V s) :=
    ι.coprod (κ.coprod (D ∘ₗ κ))
  have hΘ : ∀ e c c', Θ (e, c, c') = ι e + (κ c + D (κ c')) := fun e c c' => rfl
  -- the equation at the lowest index
  have hlocal : ∀ e c c' t, (∀ s, ht s < ht t → c' s = 0) →
      Θ (e, c, c') t = (σ t (e t) : V t) + ((c t : V t) + d t t (c' t : V t)) :=
    fun e c c' t h => by
    rw [hΘ, Pi.add_apply, Pi.add_apply, hdiag (κ c') t fun s hs => by
      show ((c' s : C s) : V s) = 0
      rw [h s hs, Submodule.coe_zero]]
    rfl
  -- the parts at one index vanish with their sum
  have hzero : ∀ t (e : E t) (c c' : C t), (σ t e : V t) + ((c : V t) + d t t c') = 0 →
      e = 0 ∧ c = 0 ∧ c' = 0 := fun t e c c' h => by
    have h1 := congrArg (d t t) h
    rw [map_add, map_add, LinearMap.mem_ker.1 (σ t e).2, hdd, add_zero, zero_add, map_zero] at h1
    obtain rfl : c = 0 := Subtype.ext (hcyc t c h1)
    rw [Submodule.coe_zero, zero_add] at h
    obtain rfl : e = 0 := by
      rw [← hσ' t e, hker]
      exact ⟨-(c' : V t), by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩
    rw [map_zero, Submodule.coe_zero, zero_add] at h
    exact ⟨rfl, rfl, Subtype.ext (hcyc t c' h)⟩
  have htri : ∀ e c c' p, (∀ s, ht s < p → Θ (e, c, c') s = 0) →
      ∀ s, ht s < p → e s = 0 ∧ c s = 0 ∧ c' s = 0 := by
    intro e c c' p h
    induction p with
    | zero => exact fun s hs => absurd hs (Nat.not_lt_zero _)
    | succ p ih =>
      intro s hs
      have ih' := ih fun r hr => h r (hr.trans p.lt_succ_self)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hlt | rfl
      · exact ih' s hlt
      · refine hzero s _ _ _ ?_
        rw [← hlocal e c c' s fun r hr => (ih' r hr).2.2]
        exact h s hs
  have hinj : Function.Injective Θ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨e, c, c'⟩ h
    have := fun s => htri e c c' (ht s + 1) (fun r _ => congrFun h r) s (ht s).lt_succ_self
    exact Prod.ext (funext fun s => (this s).1)
      (Prod.ext (funext fun s => (this s).2.1) (funext fun s => (this s).2.2))
  have hsurj : Function.Surjective Θ := by
    intro v
    suffices h : ∀ p, ∃ x, ∀ s, ht s < p → (v - Θ x) s = 0 by
      obtain ⟨x, hx⟩ := h (Finset.univ.sup ht + 1)
      exact ⟨x, (sub_eq_zero.1 (funext fun s =>
        hx s (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ s))))).symm⟩
    intro p
    induction p with
    | zero => exact ⟨0, fun s hs => absurd hs (Nat.not_lt_zero _)⟩
    | succ p ih =>
      obtain ⟨x, hx⟩ := ih
      -- solve at the indices of height `p`
      have hsol : ∀ s, ∃ (e : E s) (c c' : C s),
          (σ s e : V s) + ((c : V s) + d s s c') = (v - Θ x) s := fun s => by
        obtain ⟨z, hz, c, hc, hzc⟩ := Submodule.mem_sup.1
          ((hC s).sup_eq_top.ge (Submodule.mem_top (x := (v - Θ x) s)))
        obtain ⟨b, hb⟩ : ∃ b, d s s b = z - σ s (Ψ s ⟨z, hz⟩) := by
          have := (hker s (⟨z, hz⟩ - σ s (Ψ s ⟨z, hz⟩))).1 (by rw [map_sub, hσ', sub_self])
          exact this
        obtain ⟨z', hz', c', hc', hb'⟩ := Submodule.mem_sup.1
          ((hC s).sup_eq_top.ge (Submodule.mem_top (x := b)))
        refine ⟨Ψ s ⟨z, hz⟩, ⟨c, hc⟩, ⟨c', hc'⟩, ?_⟩
        rw [← hb', map_add, LinearMap.mem_ker.1 hz', zero_add] at hb
        rw [← hzc]
        show _ + (c + d s s c') = _
        rw [hb]
        abel
      choose e c c' hec using hsol
      refine ⟨x + (fun s => if ht s = p then e s else 0, fun s => if ht s = p then c s else 0,
        fun s => if ht s = p then c' s else 0), fun s hs => ?_⟩
      rw [map_add, ← sub_sub, Pi.sub_apply, hlocal _ _ _ s fun r hr => if_neg (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hlt | heq
      · simp [hlt.ne, hx s hlt]
      · simp only [if_pos heq, hec, sub_self]
  let Φ := LinearEquiv.ofBijective Θ ⟨hinj, hsurj⟩
  let P : (∀ s, V s) →ₗ[K] (∀ s, E s) := LinearMap.fst K _ _ ∘ₗ Φ.symm.toLinearMap
  have hP : ∀ e c c', P (Θ (e, c, c')) = e := fun e c c' =>
    congrArg Prod.fst (Φ.symm_apply_apply (e, c, c'))
  let δ := P ∘ₗ D ∘ₗ ι
  have hιP : ∀ e, P (ι e) = e := fun e => by
    have := hP e 0 0
    simpa [hΘ] using this
  have hDP : ∀ v, δ (P v) = P (D v) := fun v => by
    obtain ⟨⟨e, c, c'⟩, rfl⟩ := hsurj v
    have h1 : P (D (κ c)) = 0 := by
      have := hP 0 0 c
      simpa [hΘ] using this
    rw [hP, hΘ, map_add D, map_add D, hD, add_zero, map_add P, h1, add_zero]
    rfl
  -- the components of `P` below and at the lowest index
  have hPlow : ∀ v p, (∀ s, ht s < p → v s = 0) → ∀ s, ht s < p → P v s = 0 := fun v p h s hs => by
    obtain ⟨⟨e, c, c'⟩, rfl⟩ := hsurj v
    rw [hP]
    exact (htri e c c' p h s hs).1
  have hPat : ∀ v t, (∀ s, ht s < ht t → v s = 0) → ∀ hv : d t t (v t) = 0,
      P v t = Ψ t ⟨v t, LinearMap.mem_ker.2 hv⟩ := fun v t h hv => by
    obtain ⟨⟨e, c, c'⟩, rfl⟩ := hsurj v
    have hl := hlocal e c c' t fun s hs => (htri e c c' (ht t) h s hs).2.2
    have hv' := hv
    rw [hl, map_add, map_add, LinearMap.mem_ker.1 (σ t (e t)).2, hdd, add_zero, zero_add] at hv'
    rw [hcyc t _ hv', zero_add] at hl
    rw [hP, eq_comm]
    have : (⟨Θ (e, c, c') t, hv⟩ : LinearMap.ker (d t t)) =
        σ t (e t) + ⟨d t t (c' t), hdd t _⟩ := Subtype.ext hl
    rw [this, map_add, hσ', (hker t ⟨d t t (c' t), hdd t _⟩).2 ⟨_, rfl⟩, add_zero]
  have hιsingle : ∀ s e r, r ≠ s → ι (Pi.single s e) r = 0 := fun s e r hr => by
    show ((σ r ((Pi.single s e : ∀ s, E s) r) : LinearMap.ker (d r r)) : V r) = 0
    rw [Pi.single_eq_of_ne hr, map_zero, Submodule.coe_zero]
  have hιself : ∀ s e, ι (Pi.single s e) s = (σ s e : V s) := fun s e => by
    show ((σ s ((Pi.single s e : ∀ s, E s) s) : LinearMap.ker (d s s)) : V s) = _
    rw [Pi.single_eq_same]
  have hDι : ∀ s e t, D (ι (Pi.single s e)) t = d s t (σ s e) := fun s e t => by
    rw [blockMap_apply, Fintype.sum_eq_single s fun r hr => by rw [hιsingle s e r hr, map_zero],
      hιself]
  have hlow : ∀ s e t, ht t ≤ ht s → D (ι (Pi.single s e)) t = 0 := fun s e t hle => by
    rw [hDι]
    rcases eq_or_ne s t with rfl | hne
    · exact (σ s e).2
    · rw [hup s t hne (not_lt.2 hle), LinearMap.zero_apply]
  refine ⟨δ, fun e => ?_, fun s t hle e => ?_, fun s t hst z => ?_, ?_⟩
  · rw [show δ e = P (D (ι e)) from rfl, hDP, hD, map_zero]
  · exact hPlow _ (ht s + 1) (fun r hr => hlow s e r (Nat.lt_succ_iff.1 hr)) t
      (Nat.lt_succ_iff.2 hle)
  · have hz0 : ∀ r, ht r ≤ ht s → D (Pi.single s (z : V s)) r = 0 := fun r hr => by
      rw [blockMap_apply, Fintype.sum_eq_single s fun q hq => by
        rw [Pi.single_eq_of_ne hq, map_zero], Pi.single_eq_same]
      rcases eq_or_ne s r with rfl | hne
      · exact z.2
      · rw [hup s r hne (not_lt.2 hr), LinearMap.zero_apply]
    have hzt : D (Pi.single s (z : V s)) t = d s t z := by
      rw [blockMap_apply, Fintype.sum_eq_single s fun q hq => by
        rw [Pi.single_eq_of_ne hq, map_zero], Pi.single_eq_same]
    have hmem : d t t (d s t z) = 0 := by
      have := congrFun (hD (Pi.single s (z : V s))) t
      rwa [hdiag _ t fun r hr => hz0 r (by omega), hzt] at this
    have hPs : ∀ r, ht r ≤ ht s →
        (P (Pi.single s (z : V s)) - Pi.single s (Ψ s z)) r = 0 := fun r hr => by
      have hb : ∀ q, ht q < ht r → (Pi.single s (z : V s) : ∀ q, V q) q = 0 := fun q hq =>
        Pi.single_eq_of_ne (fun e => absurd (e ▸ hq) (not_lt.2 hr)) _
      rw [Pi.sub_apply, sub_eq_zero]
      rcases eq_or_ne r s with rfl | hne
      · refine (hPat _ r hb (by rw [Pi.single_eq_same]; exact z.2)).trans
          (Eq.trans ?_ (Pi.single_eq_same r (Ψ r z)).symm)
        exact congrArg (Ψ r)
          (Subtype.ext (show (Pi.single r (z : V r) : ∀ q, V q) r = _ from Pi.single_eq_same r _))
      · refine (hPat _ r hb (by rw [Pi.single_eq_of_ne hne, map_zero])).trans
          (Eq.trans ?_ (Pi.single_eq_of_ne hne (Ψ s z)).symm)
        exact (hker r _).2 ⟨0, (map_zero _).trans (Pi.single_eq_of_ne hne _).symm⟩
    refine ⟨hmem, ?_⟩
    have hPDz : P (D (Pi.single s (z : V s))) t = Ψ t ⟨d s t z, hmem⟩ := by
      rw [hPat _ t (fun r hr => hz0 r (by omega)) (by rw [hzt]; exact hmem)]
      exact congrArg (Ψ t) (Subtype.ext hzt)
    rw [← hDP] at hPDz
    rw [← hPDz]
    obtain ⟨w, hw, hwe⟩ : ∃ w, (∀ r, ht r ≤ ht s → w r = 0) ∧
        P (Pi.single s (z : V s)) = Pi.single s (Ψ s z) + w :=
      ⟨_, hPs, (add_sub_cancel _ _).symm⟩
    rw [hwe, map_add, Pi.add_apply, left_eq_add]
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : ht r ≤ ht s
    · rw [hw r hr, Pi.single_zero, map_zero, Pi.zero_apply]
    · exact hPlow _ (ht r + 1) (fun q hq => hlow r _ q (Nat.lt_succ_iff.1 hq)) t (by omega)
  · let π : LinearMap.ker D →ₗ[K] Homology δ :=
      Submodule.mkQ _ ∘ₗ P.restrict fun v hv => by
        rw [LinearMap.mem_ker, hDP, LinearMap.mem_ker.1 hv, map_zero]
    have hboundary : ∀ c, D (κ c) = 0 → c = 0 := fun c hc => by
      have := hinj (show Θ (0, 0, c) = Θ 0 by rw [map_zero, hΘ]; simp [hc])
      exact congrArg (fun x => x.2.2) this
    have hπs : Function.Surjective π := by
      intro y
      obtain ⟨⟨e, he⟩, rfl⟩ := Submodule.mkQ_surjective _ y
      obtain ⟨⟨e₁, c, c'⟩, hx⟩ := hsurj (D (ι e))
      obtain rfl : e₁ = 0 := by
        rw [← hP e₁ c c', hx]
        exact he
      have hc : c = 0 := hboundary c (by
        have := congrArg D hx
        rwa [hD, hΘ, map_zero ι, zero_add, map_add, hD, add_zero] at this)
      subst hc
      rw [hΘ, map_zero ι, map_zero κ, zero_add, zero_add] at hx
      refine ⟨⟨ι e - κ c', by rw [LinearMap.mem_ker, map_sub, hx, sub_self]⟩, ?_⟩
      refine congrArg (Submodule.mkQ _) (Subtype.ext ?_)
      show P (ι e - κ c') = e
      rw [map_sub, hιP, sub_eq_self]
      have := hP 0 c' 0
      simpa [hΘ] using this
    have hπk : LinearMap.ker π = (LinearMap.range D).submoduleOf (LinearMap.ker D) := by
      refine le_antisymm ?_ ?_
      · rintro ⟨v, hv⟩ h
        obtain ⟨e, he⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 h)
        have he' : δ e = P v := he
        obtain ⟨⟨e₁, c, c'⟩, hx⟩ := hsurj (v - D (ι e))
        obtain rfl : e₁ = 0 := by
          rw [← hP e₁ c c', hx, map_sub, ← he']
          exact sub_self _
        have hc : c = 0 := hboundary c (by
          have := congrArg D hx
          rwa [map_sub, hD, LinearMap.mem_ker.1 hv, sub_zero, hΘ, map_zero ι, zero_add, map_add,
            hD, add_zero] at this)
        subst hc
        rw [hΘ, map_zero ι, map_zero κ, zero_add, zero_add] at hx
        exact ⟨ι e + κ c', by rw [map_add, hx, add_sub_cancel]; rfl⟩
      · rintro ⟨_, hv⟩ ⟨w, rfl⟩
        refine LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 ⟨P w, ?_⟩)
        exact hDP w
    exact ⟨(Submodule.quotEquivOfEq _ _ hπk.symm).trans (π.quotKerEquivOfSurjective hπs)⟩

end FarTopology.KH
