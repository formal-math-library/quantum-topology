/-
The jump of the number of irreducible meetings when one of several twists varies.
-/
import Canon.Lemmas.Walker.WallCrossing.CommonCharacters
import Canon.Lemmas.Walker.WallCrossing.Jump

/-!
# One of several twists moves

Let `f` and `h` be maps from the representations of two free groups to those of a surface group, and
let finitely many twists move the image of `f`.  When the time of one of them varies, the number of
the irreducible meetings jumps as if there were no other twist: those that act before it belong to
`f`, and those that act after it are undone on the image of `h`.

## Main results

* `ComparisonTheorems.Walker.exists_twistProd_update`: one factor of a composite of twists.
* `ComparisonTheorems.Walker.compactIntersectionNumber_twistProd`: the jump.
-/

open Matrix SU2Rep Set Function Casson.HeegaardSign Casson.IsCassonOrientation
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {Γ : Type*} [Group Γ] {g m : ℕ} {χ : Γ →* Circle}
  {Q₁ Q₂ : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- One of the factors of a composite of twists, as a function of its time. -/
theorem exists_twistProd_update (T : Fin m → HandleCurve Γ g) (s : Fin m → ℝ) (i : Fin m) :
    ∃ (m₁ m₂ : ℕ) (T₁ : Fin m₁ → HandleCurve Γ g) (T₂ : Fin m₂ → HandleCurve Γ g)
      (s₁ : Fin m₁ → ℝ) (s₂ : Fin m₂ → ℝ), ∀ r,
        twistProd T (update s i r) = twistProd T₁ s₁ * (T i).twist r * twistProd T₂ s₂ := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨0, m, ![], T ∘ Fin.succ, ![], s ∘ Fin.succ, fun r => ?_⟩
      have h : update s 0 r ∘ Fin.succ = s ∘ Fin.succ :=
        funext fun j => update_of_ne (Fin.succ_ne_zero j) _ _
      rw [twistProd_succ, h, update_self]
      simp [twistProd]
    · obtain ⟨m₁, m₂, T₁, T₂, s₁, s₂, h⟩ := ih (T ∘ Fin.succ) (s ∘ Fin.succ) j
      refine ⟨m₁ + 1, m₂, Fin.cons (T 0) T₁, T₂, Fin.cons (s 0) s₁, s₂, fun r => ?_⟩
      have h5 : update s j.succ r ∘ Fin.succ = update (s ∘ Fin.succ) j r :=
        funext fun k => by
          by_cases hk : k = j
          · simp [hk]
          · simp [hk]
      rw [twistProd_succ, h5, h, update_of_ne (Fin.succ_ne_zero j).symm, twistProd_succ]
      simp only [mul_assoc]
      rfl

/-- Sets meet cleanly if and only if they do so after a common twist. -/
theorem meetCleanly_twist_iff (T : HandleCurve Γ g) (r : ℝ) :
    MeetCleanly (T.twist r '' Q₁) (T.twist r '' Q₂) χ ↔ MeetCleanly Q₁ Q₂ χ := by
  refine ⟨fun h => ?_, fun h => h.twist T r⟩
  have h1 := h.twist T (-r)
  rwa [HandleCurve.image_twist_twist, HandleCurve.image_twist_twist, neg_add_cancel,
    HandleCurve.twist_zero, Equiv.Perm.coe_one, image_id, image_id] at h1

/-- Sets meet cleanly if and only if they do so after the same twists. -/
theorem meetCleanly_twistProd_iff (T : Fin m → HandleCurve Γ g) (s : Fin m → ℝ) :
    MeetCleanly (twistProd T s '' Q₁) (twistProd T s '' Q₂) χ ↔ MeetCleanly Q₁ Q₂ χ := by
  induction m with
  | zero => simp [twistProd]
  | succ m ih => rw [image_twistProd_succ, image_twistProd_succ, meetCleanly_twist_iff, ih]

variable {G₁ G₂ κ : Type*} [Group G₁] [Group G₂] [Fintype κ]
  [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
  {f : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {h : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- **The irreducible meetings of two maps form a compact set** if the reducible ones are clean. -/
theorem isCompact_setOf_eq_of_isCleanPair {y : κ → Γ} (hy : Surjective (FreeGroup.lift y))
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    (hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ τ, E (fun i p q => (τ (δ i)).1 p q) = fun p q => (h τ γ).1 p q)
    (hfc : ∀ k σ, f (SU2Rep.conj k σ) = SU2Rep.conj k (f σ))
    (hhc : ∀ k τ, h (SU2Rep.conj k τ) = SU2Rep.conj k (h τ)) (hfi : Injective f) (hhi : Injective h)
    {F : irreducibleLocus G₁ → irreducibleLocus Γ} {H : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hF : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (F ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (f σ))
    (hH : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (H ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (h τ))
    (hc : ∀ σ τ, f σ = h τ → ¬SU2Rep.IsIrreducible σ → IsCleanPair f h σ τ) :
    IsCompact {p : irreducibleLocus G₁ × irreducibleLocus G₂ | F p.1 = H p.2} := by
  have := t2Space_repSpace (Γ := Γ)
  have hfs := smoothFamily_const hf
  have hhs := smoothFamily_const hh
  obtain ⟨K, hK, hFK⟩ := exists_isCompact_meetings_of_isCleanPair (F := fun z => F z.2)
    (H := fun z => H z.2) hfs hhs (fun _ => hfc) (fun _ => hhc) (fun _ => hfi) (fun _ => hhi)
    (fun _ => hF) (fun _ => hH) hy x₁ x₂ (isCompact_singleton (x := 0)) fun _ _ => hc
  have hF' := contMDiff_classes (n := 6 * g - 6) (R := fun z => F z.2)
    (hasTangentCharts_of_freeGroupBasis x₁) hfs fun _ => hF
  have hH' := contMDiff_classes (n := 6 * g - 6) (R := fun z => H z.2)
    (hasTangentCharts_of_freeGroupBasis x₂) hhs fun _ => hH
  exact hK.of_isClosed_subset (isClosed_eq
    (hF'.continuous.comp ((Continuous.prodMk_right 0).comp continuous_fst))
    (hH'.continuous.comp ((Continuous.prodMk_right 0).comp continuous_snd))) fun q hq =>
      hFK 0 rfl q.1 q.2 hq

/-- **The jump of the number of irreducible meetings** when one of several twists varies: it is half
of the number of the common characters at which the meeting is not clean at some time in between,
counted with these times. -/
theorem compactIntersectionNumber_twistProd (T : Fin m → HandleCurve Γ g) (s : Fin m → ℝ)
    (i : Fin m) (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    (hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ τ, E (fun i p q => (τ (δ i)).1 p q) = fun p q => (h τ γ).1 p q)
    (hfc : ∀ k σ, f (SU2Rep.conj k σ) = SU2Rep.conj k (f σ))
    (hhc : ∀ k τ, h (SU2Rep.conj k τ) = SU2Rep.conj k (h τ))
    (hfl : ∀ i, ∃ (k : ℕ) (δ : Fin k → Γ)
      (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
        ∀ σ, L (fun l p q => (f σ (δ l)).1 p q) = fun p q => (σ (x₁ i)).1 p q)
    (hhl : ∀ i, ∃ (k : ℕ) (δ : Fin k → Γ)
      (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
        ∀ τ, L (fun l p q => (h τ (δ l)).1 p q) = fun p q => (τ (x₂ i)).1 p q)
    {F : ℝ × irreducibleLocus G₁ → irreducibleLocus Γ}
    {H : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hF : ∀ r σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (F (r, ⟨RepSpace.mk σ, hσ⟩)).1 = RepSpace.mk (twistProd T (update s i r) (f σ)))
    (hH : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (H ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (h τ))
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation (T i).a (T i).b oS) {χ : κ → Γ →* Circle} (hχ : Injective χ)
    {α : κ → G₁ →* Circle} {β : κ → G₂ →* Circle}
    (hα : ∀ k, f (abelianRep (α k)) = abelianRep (χ k))
    (hβ : ∀ k, h (abelianRep (β k)) = abelianRep (χ k))
    (hA : ∀ χ', abelianRep χ' ∈ range f → abelianRep χ' ∈ range h → χ' ∈ range χ)
    (hD : ∀ k, ∃ D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ,
      HasAngleMatrix (standardTuple (T i).a (T i).b) f x₁ (abelianRep (α k))
        (of fun p j => D p (sides g (Sum.inl j))) ∧
      HasAngleMatrix (standardTuple (T i).a (T i).b) h x₂ (abelianRep (β k))
        (of fun p j => -D p (sides g (Sum.inr j))) ∧ 0 < (-1) ^ g * D.det)
    {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂)
    (hc₁ : ∀ k, MeetCleanly (twistProd T (update s i r₁) '' range f) (range h) (χ k))
    (hc₂ : ∀ k, MeetCleanly (twistProd T (update s i r₂) '' range f) (range h) (χ k)) :
    (compactIntersectionNumber o₁ o₂ oS (fun a => F (r₁, a)) H : ℝ) =
      compactIntersectionNumber o₁ o₂ oS (fun a => F (r₂, a)) H + (∑ k, {r ∈ Ioo r₁ r₂ |
        ¬MeetCleanly (twistProd T (update s i r) '' range f) (range h) (χ k)}.ncard : ℕ) / 2 := by
  obtain ⟨m₁, m₂, T₁, T₂, s₁, s₂, hs⟩ := exists_twistProd_update T s i
  obtain ⟨Φ, hΦ, hΦ₁⟩ : ∃ Φ, IsStratifiedIsotopy Φ ∧ Φ 1 = twistProd T₁ s₁ :=
    ⟨_, isStratifiedIsotopy_twistProd T₁ s₁, by simp⟩
  obtain ⟨Ψ, hΨ, hΨ₁⟩ : ∃ Ψ, IsStratifiedIsotopy Ψ ∧ Ψ 1 = twistProd T₂ s₂ :=
    ⟨_, isStratifiedIsotopy_twistProd T₂ s₂, by simp⟩
  set f' : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ :=
    fun σ => Ψ 1 (f σ) with hf'
  set h' : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ :=
    fun τ => (Φ 1)⁻¹ (h τ) with hh'
  have hΘ := (T i).isStratifiedIsotopy_twist
  -- the maps `f'` and `h'` have the properties of `f` and `h`
  have hfs := exists_contDiff_of_family (hΨ.smooth.comp_smoothFamily (smoothFamily_const hf)) 1
  have hhs := exists_contDiff_of_family (hΦ.inv.smooth.comp_smoothFamily (smoothFamily_const hh)) 1
  have hfc' : ∀ k σ, f' (SU2Rep.conj k σ) = SU2Rep.conj k (f' σ) := fun k σ => by
    simp only [hf', hfc, hΨ.map_conj]
  have hhc' : ∀ k τ, h' (SU2Rep.conj k τ) = SU2Rep.conj k (h' τ) := fun k τ => by
    simp only [hh', hhc, hΦ.inv.map_conj]
  have hfl' := fun i => hΨ.exists_leftInverse 1 (hfl i)
  have hhl' := fun i => hΦ.inv.exists_leftInverse 1 (hhl i)
  have hΨχ := fun χ : Γ →* Circle => hΨ.map_reducible 1 (not_isIrreducible_abelianRep χ)
  have hΦχ := fun χ : Γ →* Circle => hΦ.inv.map_reducible 1 (not_isIrreducible_abelianRep χ)
  have hα' : ∀ k, f' (abelianRep (α k)) = abelianRep (χ k) := fun k =>
    (congrArg (Ψ 1) (hα k)).trans (hΨχ _)
  have hβ' : ∀ k, h' (abelianRep (β k)) = abelianRep (χ k) := fun k =>
    (congrArg (Φ 1).symm (hβ k)).trans (hΦχ _)
  have hA' : ∀ χ', abelianRep χ' ∈ range f' → abelianRep χ' ∈ range h' → χ' ∈ range χ := by
    rintro χ' ⟨σ, hσ⟩ ⟨τ, hτ⟩
    exact hA χ' ⟨σ, (Ψ 1).injective (hσ.trans (hΨχ _).symm)⟩
      ⟨τ, (Φ 1).symm.injective (hτ.trans (hΦχ _).symm)⟩
  have hD' : ∀ k, ∃ D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ,
      HasAngleMatrix (standardTuple (T i).a (T i).b) f' x₁ (abelianRep (α k))
        (of fun p j => D p (sides g (Sum.inl j))) ∧
      HasAngleMatrix (standardTuple (T i).a (T i).b) h' x₂ (abelianRep (β k))
        (of fun p j => -D p (sides g (Sum.inr j))) ∧ 0 < (-1) ^ g * D.det := fun k => by
    obtain ⟨D, h₁, h₂, h₃⟩ := hD k
    exact ⟨D, h₁.isotopy hΨ 1 hf hfc (hα k), h₂.isotopy hΦ.inv 1 hh hhc (hβ k), h₃⟩
  -- clean meetings at the time `r`
  have himg : ∀ r, Φ 1 '' ((T i).twist r '' range f') = twistProd T (update s i r) '' range f :=
    fun r => by
      rw [hs, ← hΦ₁, ← hΨ₁, hf', ← range_comp, ← range_comp, ← range_comp]
      rfl
  have himg' : Φ 1 '' range h' = range h := by
    rw [hh', ← range_comp]
    exact congrArg range (funext fun τ => (Φ 1).apply_symm_apply _)
  have hmeet : ∀ r k, MeetCleanly ((T i).twist r '' range f') (range h') (χ k) ↔
      MeetCleanly (twistProd T (update s i r) '' range f) (range h) (χ k) := fun r k => by
    rw [← meetCleanly_twistProd_iff T₁ s₁, ← hΦ₁, himg, himg']
  -- the maps of classes
  obtain ⟨F', hF'⟩ := exists_classFamily (f := fun r σ => (T i).twist r (f' σ))
    (fun r k σ => by rw [hfc', hΘ.map_conj]) fun r σ hσ => by
      have h1 := mk_mem_irreducibleLocus_iff.1
        (hF 0 σ (mk_mem_irreducibleLocus_iff.2 hσ) ▸ (F _).2)
      rw [hs, ← hΦ₁, ← hΨ₁, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hΦ.isIrreducible_iff,
        hΘ.isIrreducible_iff] at h1
      exact (hΘ.isIrreducible_iff r).2 h1
  obtain ⟨H', hH'⟩ := exists_classFamily (f := fun _ => h') (fun _ => hhc') fun _ τ hτ =>
    (hΦ.inv.isIrreducible_iff 1).2 (mk_mem_irreducibleLocus_iff.1
      (hH τ (mk_mem_irreducibleLocus_iff.2 hτ) ▸ (H _).2))
  have hnum : ∀ r, (∀ k, MeetCleanly (twistProd T (update s i r) '' range f) (range h) (χ k)) →
      compactIntersectionNumber o₁ o₂ oS (fun a => F (r, a)) H =
        compactIntersectionNumber o₁ o₂ oS (fun a => F' (r, a)) fun b => H' (0, b) := fun r hr => by
    have hfr := exists_contDiff_of_family (hΘ.smooth.comp_smoothFamily (smoothFamily_const hfs)) r
    have hfrc : ∀ k σ, (T i).twist r (f' (SU2Rep.conj k σ)) =
        SU2Rep.conj k ((T i).twist r (f' σ)) := fun k σ => by rw [hfc', hΘ.map_conj]
    have hcompact := isCompact_setOf_eq_of_isCleanPair (F := fun a => F' (r, a))
      (H := fun b => H' (0, b)) (surjective_lift_standardTuple (T i).isStandardGenerators) x₁ x₂ hfr
      hhs hfrc hhc' (((T i).twist r).injective.comp (injective_of_leftInverse hfl'))
      (injective_of_leftInverse hhl') (hF' r) (hH' 0) fun σ τ hm hσ =>
        isCleanPair_isotopy_of_meetCleanly hΘ hfs hhs hfc' hhc' hfl' hhl' hα' hβ' hA' (fun k => by
          obtain ⟨D, h₁, h₂, h₃⟩ := hD' k
          exact ⟨D, h₁, h₂, fun h => by simp [h] at h₃⟩) (fun k => (hmeet r k).2 (hr k)) hm hσ
    refine compactIntersectionNumber_isotopy hΦ 1 x₁ x₂ (smoothFamily_const hfr)
      (smoothFamily_const hhs) hfrc hhc' (hF' r) (hH' 0) (fun σ hσ => ?_) (fun τ hτ => ?_) hcompact
    · rw [hF, hs, ← hΦ₁, ← hΨ₁]
      rfl
    · rw [hH]
      exact congrArg RepSpace.mk ((Φ 1).apply_symm_apply _).symm
  rw [hnum r₁ hc₁, hnum r₂ hc₂]
  refine (compactIntersectionNumber_twist (f := f') (h := h') (T i) x₁ x₂ hfs hhs hfc' hhc' hfl'
    hhl' hF' (hH' 0) ho₁ ho₂ hoS hχ hα' hβ' hA' hD' h12 (fun k => (hmeet r₁ k).2 (hc₁ k))
    fun k => (hmeet r₂ k).2 (hc₂ k)).trans ?_
  simp only [hmeet]

end ComparisonTheorems.Walker
