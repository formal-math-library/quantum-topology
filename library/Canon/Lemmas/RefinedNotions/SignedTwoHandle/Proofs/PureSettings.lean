/-
Pure exchanges of circles of an admissible multi-diagram, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.LabelledPoints
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.SignedExchanges
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.AdmissibleTranslates
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatExchanges

/-!
# Pure exchanges with signs

The families of an admissible multi-diagram are lower circles and upper circles of two handlebodies.
A winding along first upper circles comes from lower and second upper ones when a multiple does.
Then the last corners of two triangles with one label are joined by a disc when their other corners
are, so the generators with one label for each handlebody are a signed exchange in the hat flavour.
This stays so when a small translate of the first upper circles joins the families, so the morphisms
of signed triangles with a hat top are unique.

## Main definitions

* `RefinedNotions.IsPureSetting`: the families.

## Main results

* `RefinedNotions.IsPureSetting.isSignedExchange`: the signed exchange.
* `RefinedNotions.IsPureSetting.marked`: the families on a marked surface.
* `RefinedNotions.IsPureSetting.hasTranslate`: the translate.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.MultiDiagram
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality Bruschlinsky
open RefinedNotions.SignedNaturality
open FloerAnalysis.Isotopy (bandCurve)

noncomputable section

namespace RefinedNotions

/-- Under an isomorphism elements of a submodule still lie in another one when a multiple does. -/
theorem isPureIn_submoduleOf_map_iff {M M' : Type*} [AddCommGroup M] [AddCommGroup M']
    {V W : Submodule ℤ M} (e : M ≃ₗ[ℤ] M') :
    IsPureIn ((W.map e.toLinearMap).submoduleOf (V.map e.toLinearMap)) ↔
      IsPureIn (W.submoduleOf V) := by
  refine ⟨fun h L n hn hL => ?_, ?_⟩
  · obtain ⟨L', hL', h'⟩ := h ⟨e L, L, L.2, rfl⟩ n hn ⟨_, hL, map_zsmul e n L.1⟩
    exact (congrArg (· ∈ W) (e.injective h')).mp hL'
  · rintro h ⟨_, L, hL, rfl⟩ n hn ⟨L', hL', h'⟩
    obtain rfl : L' = n • L := e.injective (h'.trans (map_zsmul e n L).symm)
    exact ⟨L, h ⟨L, hL⟩ n hn hL', rfl⟩

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {T T' : Set (Fin N)} {i j : Fin N}

/-- **The guard** with the value at the basepoint prescribed, on an admissible multi-diagram. -/
theorem hasDomainGuard_range (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j) (hD : D.IsAdmissible)
    {B : AddSubgroup (D.Surface → ℤ)} (hB : B ≤ blockDomains D univ) (S : Set (D.Generator i j)) :
    HasDomainGuard D B (range D.w) S := by
  intro x _ φ n g P hP _ hg hw hle p hp
  have hPD := isMultiPeriodicDomain_of_blockDomains (hB hP)
  have hn : g (D.w m) = n := by
    have := hw _ (mem_range_self m)
    have := (hPD i).2.1 _ (mem_range_self m)
    omega
  have h := hD.eq_zero_of_nonneg (φ := (fun p => g p - g (D.w m)) + P)
    (D.multiPeriodicDomains.add_mem (isMultiPeriodicDomain_of_blockDomains
      (sub_const_mem_blockDomains hk m hij (mem_univ i) (mem_univ j) hg)) hPD) (fun q hq => by
        have := hle q hq
        simp only [Pi.add_apply]
        omega) hp
  simp only [Pi.add_apply] at h
  omega

/-- **The generators with one label** between lower and upper circles of an admissible
multi-diagram, for the flavour `hat`. -/
theorem isSideSetting_hat_labelGenerators (hk : D.k = 1) (hD : D.IsAdmissible)
    (hne : ∀ a ∈ T, ∀ b ∈ T', a ≠ b)
    (hT : ∀ a ∈ T, ∀ b ∈ T, AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b))
    (hT' : ∀ a ∈ T', ∀ b ∈ T', AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b))
    (κ : H1 D.Surface) : IsSideSetting D m .hat T T' (labelGenerators D m κ) where
  one := hk
  ne := hne
  lower := isSide_of_isAdmissible hD hT
  upper := isSide_of_isAdmissible hD hT'
  closed _ _ _ _ hab := isClassClosed_labelGenerators hab
  guard a ha b hb := hasDomainGuard_range hk m (hne a ha b hb) hD
    (sup_le (blockDomains_mono (subset_univ _)) (blockDomains_mono (subset_univ _))) _
  strong h := absurd h (by simp [Flavour.hat])
  mem_lower a' ha' a ha b hb h _ hy _ _ := fun ⟨ψ⟩ => mem_labelGenerators_iff_lower h
    (hne a ha b hb) (hne a' ha' b hb) hy ψ ((isSide_of_isAdmissible hD hT).isBlock a' ha' a ha)
  mem_upper a ha b hb b' hb' h _ hy _ _ := fun ⟨ψ⟩ => mem_labelGenerators_iff_upper (hne a ha b hb)
    h (hne a ha b' hb') hy ψ ((isSide_of_isAdmissible hD hT').isBlock b hb b' hb')

/-- The families with `σ a = 0` are lower circles of an admissible multi-diagram, those with
`σ a = 1` and with `σ a = 2` are upper circles of two handlebodies.  A winding along the first upper
circles comes from the others when a multiple does, and the span of the upper ones is pure. -/
structure IsPureSetting (D : MultiDiagram N) (m : Fin D.k) (σ : Fin N → Fin 3) : Prop where
  /-- There is one basepoint. -/
  one : D.k = 1
  /-- The multi-diagram is admissible. -/
  admissible : D.IsAdmissible
  /-- The families of one handlebody. -/
  joined : ∀ a b, σ a = σ b → AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b)
  /-- The windings along the first upper circles. -/
  span : ∀ i j l, σ i = 0 → σ j = 1 → σ l = 2 →
    IsPureIn ((familySpan D i ⊔ familySpan D l).submoduleOf (familySpan D j))
  /-- The windings along the upper circles. -/
  pure : ∀ j l, σ j = 1 → σ l = 2 → IsPureIn (familySpan D j ⊔ familySpan D l)

namespace IsPureSetting

variable {σ : Fin N → Fin 3} (H : IsPureSetting D m σ)
include H

/-- The generators with one label for each handlebody are an exchange. -/
theorem isHatExchange {S : ∀ a b : Fin N, Set (D.Generator a b)} {κ κ' : H1 D.Surface}
    (hS : ∀ a b, σ a = 0 → σ b = 1 → S a b = labelGenerators D m κ a b)
    (hS' : ∀ a b, σ a = 0 → σ b = 2 → S a b = labelGenerators D m κ' a b) :
    IsHatExchange D m .hat (σ ⁻¹' {0}) (σ ⁻¹' {1}) (σ ⁻¹' {2}) S where
  levels := by simp [Flavour.hat]
  admissible := H.admissible
  fst := (isSideSetting_hat_labelGenerators H.one H.admissible
    (fun a ha b hb h => absurd (ha.symm.trans (h ▸ hb)) (by decide))
    (fun a ha b hb => H.joined a b (ha.trans hb.symm))
    (fun a ha b hb => H.joined a b (ha.trans hb.symm)) κ).congr fun a ha b hb => (hS a b ha hb).symm
  snd := (isSideSetting_hat_labelGenerators H.one H.admissible
    (fun a ha b hb h => absurd (ha.symm.trans (h ▸ hb)) (by decide))
    (fun a ha b hb => H.joined a b (ha.trans hb.symm))
    (fun a ha b hb => H.joined a b (ha.trans hb.symm)) κ').congr fun a ha b hb =>
      (hS' a b ha hb).symm
  ne a ha b hb h := absurd (ha.symm.trans (h ▸ hb)) (by decide)

/-- **The generators with one label** for each handlebody are a signed exchange. -/
theorem isSignedExchange {S : ∀ a b : Fin N, Set (D.Generator a b)} {κ κ' : H1 D.Surface}
    (hS : ∀ a b, σ a = 0 → σ b = 1 → S a b = labelGenerators D m κ a b)
    (hS' : ∀ a b, σ a = 0 → σ b = 2 → S a b = labelGenerators D m κ' a b) :
    IsSignedExchange D m (σ ⁻¹' {0}) (σ ⁻¹' {1}) (σ ⁻¹' {2}) S :=
  have G := H.isHatExchange hS hS'
  { fst := G.fst
    snd := G.snd
    turn := G.turn
    hasOneTorsionClass := fun j hj l hl =>
      hasOneTorsionClass_of_isPureIn H.one m (G.ne j hj l hl) (H.pure j l hj hl)
    corner := fun i hi j hj l hl => ⟨isProductSetting_hat_of (G.product hi hj hl),
      fun hv hv' hy ψ ψ' hx => joinedPoints_of_isPureIn H.one (G.snd.ne i hi l hl)
        (H.span i j l hi hj hl) hx hy (hS' i l hi hl ▸ hv) (hS' i l hi hl ▸ hv') ψ ψ'⟩
    first := fun i hi j hj j' hj' l hl hjj' =>
      { one := H.one
        closed₁ := G.fst.closed i hi j hj
        closed₂ := isClassClosed_torsionGenerators m
        closed₃ := isClassClosed_torsionGenerators m
        closed := G.snd.closed i hi l hl
        mem := fun {x y _ _ p} hx hy _ _ ψ _ =>
          (G.fst.mem_upper i hi j hj j' hj' hjj' y hy x p ⟨ψ⟩).1 hx
        mem' := fun {_ y z _ q} _ hy hz _ ψ _ =>
          (G.turn.mem_lower j hj j' hj' l hl hjj' y hy z q ⟨ψ⟩).1 hz
        antichain := fun _ _ _ _ => hasRectangleAntichain_of_isAdmissible H.admissible
          (G.fst.ne i hi j hj) hjj' (G.ne j' hj' l hl) (G.snd.ne i hi l hl) _ _ _ _ }
    second := fun i hi j hj l hl l' hl' hll' =>
      { one := H.one
        closed₁ := G.fst.closed i hi j hj
        closed₂ := isClassClosed_torsionGenerators m
        closed₃ := isClassClosed_torsionGenerators m
        closed := G.snd.closed i hi l' hl'
        mem := fun {_ _ z v p} _ _ hz hv _ ψ =>
          (G.snd.mem_upper i hi l hl l' hl' hll' z hz p v ⟨ψ⟩).2 hv
        mem' := fun {_ y z _ q} _ hy hz _ ψ _ =>
          (G.turn.mem_upper j hj l hl l' hl' hll' z hz y q ⟨ψ⟩).1 hy
        antichain := fun _ _ _ _ => hasRectangleAntichain_of_isAdmissible H.admissible
          (G.fst.ne i hi j hj) (G.ne j hj l hl) hll' (G.snd.ne i hi l' hl') _ _ _ _ }
    lower := fun i hi i' hi' j hj l hl hii' =>
      { one := H.one
        closed₁ := isClassClosed_torsionGenerators m
        closed₂ := G.fst.closed i' hi' j hj
        closed₃ := isClassClosed_torsionGenerators m
        closed := G.snd.closed i hi l hl
        mem := fun {x y _ _ p} hx hy _ _ ψ _ =>
          (G.fst.mem_lower i hi i' hi' j hj hii' x hx y p ⟨ψ⟩).1 hy
        mem' := fun {x _ _ v q} hx _ _ hv _ ψ =>
          (G.snd.mem_lower i hi i' hi' l hl hii' x hx q v ⟨ψ⟩).2 hv
        antichain := fun _ _ _ _ => hasRectangleAntichain_of_isAdmissible H.admissible hii'
          (G.fst.ne i' hi' j hj) (G.ne j hj l hl) (G.snd.ne i hi l hl) _ _ _ _ } }

/-- **The families on a marked surface.** -/
theorem marked (Z : MarkedSurface D.Surface) : IsPureSetting (markedMulti D Z) m σ where
  one := H.one
  admissible := isAdmissible_marked H.admissible Z
  joined a b h := areEquivalentFamilies_map Z.map (H.joined a b h)
  span i j l hi hj hl := by
    rw [familySpan_marked, familySpan_marked, familySpan_marked, ← Submodule.map_sup]
    exact (isPureIn_submoduleOf_map_iff _).2 (H.span i j l hi hj hl)
  pure j l hj hl := by
    rw [familySpan_marked, familySpan_marked, ← Submodule.map_sup]
    exact (H.pure j l hj hl).map _

end IsPureSetting

variable {M : MultiDiagram 3} {m : Fin M.k}

/-- **A small translate of the first upper circles** joins the families, with the generators with
one label. -/
theorem IsPureSetting.hasTranslate (H : IsPureSetting M m id) (κ κ' : H1 M.Surface)
    (Δ : MultiAnalyticData M) :
    HasTranslate m Δ (labelGenerators M m κ 0 1) (labelGenerators M m κ' 0 2) := by
  obtain ⟨G, u, h, Δ', hM, -, hg, hV⟩ := exists_isMarkedTranslate M 1 Δ
  have hjoin : AreEquivalentFamilies (M.w m) (M.curve 1) ((M.addFamily h).curve 3) ∧
      AreEquivalentFamilies (M.w m) ((M.addFamily h).curve 3) (M.curve 1) := by
    obtain ⟨hj, hu, -, Q, hw, hG, -⟩ := hM
    have hiso := Isotopy.isSmoothCircleIsotopy_mono (hG.isSmoothCircleIsotopy_bandCurve (v := 0)
      (v' := u) (by simp) hu) (singleton_subset_iff.2 (hw (mem_range_self m)))
    rw [← hj] at hiso
    exact ⟨.single (.inl hiso), .single (.inl (MOV.isSmoothCircleIsotopy_symm hiso))⟩
  have hspan : familySpan (M.addFamily h) 3 = familySpan (M.addFamily h) 1 :=
    FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies hjoin.2
  have H' : IsPureSetting (M.addFamily h) m ![0, 1, 2, 1] := by
    refine ⟨H.one, isAdmissible_addTranslate H.admissible hM h, fun a b hab => ?_,
      fun i j l hi hj hl => ?_, fun j l hj hl => ?_⟩
    · fin_cases a <;> fin_cases b <;>
        first | exact .refl | exact hjoin.1 | exact hjoin.2 | cases hab
    · obtain rfl : i = 0 := by fin_cases i <;> first | rfl | cases hi
      obtain rfl : l = 2 := by fin_cases l <;> first | rfl | cases hl
      have := H.span 0 1 2 rfl rfl rfl
      fin_cases j <;> first | exact absurd hj (by decide) | exact this | exact hspan.symm ▸ this
    · obtain rfl : l = 2 := by fin_cases l <;> first | rfl | cases hl
      have := H.pure 1 2 rfl rfl
      fin_cases j <;> first | exact absurd hj (by decide) | exact this | exact hspan.symm ▸ this
  refine ⟨_, h, Δ', fun a b => labelGenerators (M.addFamily h) m (![κ, κ, κ', κ] b) a b, hg, hV,
    rfl, rfl, ?_⟩
  have key := H'.isSignedExchange (S := fun a b =>
    labelGenerators (M.addFamily h) m (![κ, κ, κ', κ] b) a b) (κ := κ) (κ' := κ')
    (fun a b _ hb => by fin_cases b <;> first | rfl | exact absurd hb (by decide))
    (fun a b _ hb => by fin_cases b <;> first | rfl | exact absurd hb (by decide))
  convert key using 1 <;> refine Set.ext fun a => ?_ <;> fin_cases a <;> simp

end RefinedNotions
