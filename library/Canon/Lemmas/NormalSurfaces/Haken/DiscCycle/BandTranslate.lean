/-
The translates of a wall band.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.WallBand

/-!
# Translates of a band

The trace curves inside a wall band are finitely many.  If a translate of an end were inside, the
middles there have the colour of those at the ends, so its twin would be inside too; then the
translated band would be inside with fewer curves inside, though it has as many.  So no translate
of a trace inside is an end, and where a translate shares an end it has the side of the band.

## Main results

* `NormalSurfaces.Haken.Naming.IsWallBand.finite_innerClasses`: finitely many curves inside.
* `NormalSurfaces.Haken.Naming.IsWallBand.inner`: no translate of a trace inside is an end.
* `NormalSurfaces.Haken.Naming.IsWallBand.same`: translates with a common end have one side.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  {N : Naming g hx} {hκ : ∀ f, κ f * κ (g.partner f) = 1}

/-- Colours of the vertices lift. -/
theorem isVertexColour_lift {u : τ → Fin 4 → ZMod 2} (hu : IsVertexColour g x u) :
    IsVertexColour (liftGluing g κ hκ) (liftCoordinates G x) fun t => u t.1 where
  glue F i hi := hu.glue (F.1.1, F.2) i hi
  edge o := hu.edge ⟨(o.1.1.1, o.1.2), o.2⟩

namespace IsWallBand

variable {k : G} {n : ℕ} {f : ℤ → CellFlag (liftCoordinates G x) × ℕ}
  {U : CellFlag (liftCoordinates G x) × ℕ → Bool} (hB : N.IsWallBand hκ k n f U)
include hB

/-- The band is one on both sides along a curve inside. -/
theorem eq_true_of_inner {a b : CellFlag (liftCoordinates G x) × ℕ}
    (hja : ¬ jumpsIn U a) (hUa : U a = true)
    (h : (N.lift hκ).traceSetoid a b) :
    ¬ jumpsIn U b ∧ U b = true := by
  have hjb : ¬ jumpsIn U b := fun hj => hja ((jumpsIn_congr hB.side.patch h).2 hj)
  refine ⟨hjb, ?_⟩
  have e := hB.side.patch _ _ ((N.lift hκ).patchSetoid_traceSide h true)
  have hside : ∀ {c : CellFlag (liftCoordinates G x) × ℕ}, ¬ jumpsIn U c →
      U (traceSide c true) = U c := fun {c} hc => by
    have e : U c = U (c.1, c.2 + 1) := not_not.1 hc
    unfold traceSide
    split_ifs
    exacts [rfl, e.symm]
  rw [hside hja, hside hjb, hUa] at e
  exact e.symm

/-- **Finitely many curves run inside.** -/
theorem finite_innerClasses
    (hinf : ∀ p, (N.lift hκ).IsTrace p.1 p.2 → {q | (N.lift hκ).traceSetoid p q}.Infinite) :
    {C | ∃ s, (N.lift hκ).IsTrace s.1 s.2 ∧ ¬ jumpsIn U s ∧ U s = true ∧
      (N.lift hκ).traceClass s = C}.Finite := by
  classical
  set M := N.lift hκ
  obtain ⟨R, hR, hrep⟩ := hB.side.finite.exists_finite
  have hR' : {rv : CellFlag (liftCoordinates G x) × ℕ | rv.1 ∈ R ∧ M.IsRegion rv.1 rv.2}.Finite :=
    finite_regions hR
  -- a trace inside is a translate of one of finitely many
  have hdown : ∀ s, M.IsTrace s.1 s.2 → ¬ jumpsIn U s → U s = true →
      ∃ r ∈ R, ∃ j : ℤ, translateRegion (k ^ j) (r, s.2) = s ∧ M.IsRegion r s.2 ∧
        M.IsTrace r s.2 ∧ ¬ jumpsIn U (r, s.2) ∧ U (r, s.2) = true := by
    intro s hs hj hU
    obtain ⟨r, hr, j, hjr⟩ := hrep s.1 ⟨s, hU, rfl⟩
    have e : translateRegion (k ^ j) (r, s.2) = s := Prod.ext hjr rfl
    have hUk := fun p => apply_translateRegion_zpow hB.side.periodic j p
    have ht : M.IsTrace r s.2 := (N.isTrace_translate hκ (k ^ j) (r, s.2)).1 (by rw [e]; exact hs)
    refine ⟨r, hr, j, e, ht.isRegion.1, ht, fun hjmp => hj ?_, ?_⟩
    · rw [← e]
      unfold jumpsIn at hjmp ⊢
      rw [hUk]
      exact fun he => hjmp (he.trans (hUk (r, s.2 + 1)))
    · rw [← hUk, e]
      exact hU
  -- each is periodic
  have hex : ∀ a, ∃ d : ℤ, d ≠ 0 ∧ (M.IsTrace a.1 a.2 → ¬ jumpsIn U a → U a = true →
      M.traceSetoid a (translateRegion (k ^ d) a)) := by
    intro a
    by_cases ha : M.IsTrace a.1 a.2 ∧ ¬ jumpsIn U a ∧ U a = true
    swap; · exact ⟨1, one_ne_zero, fun h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ ha⟩
    obtain ⟨ha₁, ha₂, ha₃⟩ := ha
    have hin : ∀ b, M.traceSetoid a b → M.IsTrace b.1 b.2 ∧ ¬ jumpsIn U b ∧ U b = true :=
      fun b hb => ⟨(M.isTrace_iff_of_traceSetoid hb).1 ha₁, hB.eq_true_of_inner ha₂ ha₃ hb⟩
    have hmap : ∀ b, M.traceSetoid a b → ∃ rv, (rv.1 ∈ R ∧ M.IsRegion rv.1 rv.2) ∧
        ∃ j : ℤ, translateRegion (k ^ j) rv = b := fun b hb => by
      obtain ⟨h₁, h₂, h₃⟩ := hin b hb
      obtain ⟨r, hr, j, e, hreg, -⟩ := hdown b h₁ h₂ h₃
      exact ⟨(r, b.2), ⟨hr, hreg⟩, j, e⟩
    choose! rv hrv j hj using hmap
    obtain ⟨b, hb, c, hc, hbc, he⟩ := (hinf a ha₁).exists_ne_map_eq_of_mapsTo
      (f := rv)
      (t := {p : CellFlag (liftCoordinates G x) × ℕ | p.1 ∈ R ∧ M.IsRegion p.1 p.2}) hrv hR'
    refine ⟨j c - j b, fun h0 => hbc ?_, fun _ _ _ => ?_⟩
    · rw [← hj b hb, ← hj c hc, he, sub_eq_zero.1 h0]
    · have e : translateRegion (k ^ (j c - j b)) b = c := by
        refine (congrArg _ (hj b hb).symm).trans ?_
        rw [translateRegion_mul, ← zpow_add, sub_add_cancel, he, hj c hc]
      have hh := N.traceSetoid_translate hκ (k ^ (j c - j b)) hb
      rw [e] at hh
      exact Setoid.trans' _ hc (Setoid.symm' _ hh)
  choose d hd0 hd using hex
  refine ((hR'.biUnion fun rv _ => (Set.finite_Ico (0 : ℤ) |d rv|).image fun j =>
    M.traceClass (translateRegion (k ^ j) rv))).subset ?_
  rintro C ⟨s, hs, hjs, hUs, rfl⟩
  obtain ⟨r, hr, j, e, hreg, ht, hjr, hUr⟩ := hdown s hs hjs hUs
  set a : CellFlag (liftCoordinates G x) × ℕ := (r, s.2)
  have hper : ∀ q : ℤ, M.traceSetoid a (translateRegion (k ^ (d a * q)) a) := by
    intro q
    induction q using Int.induction_on with
    | zero => rw [mul_zero, zpow_zero, translateRegion_one]
    | succ q ih =>
      have h := N.traceSetoid_translate hκ (k ^ d a) ih
      rw [translateRegion_mul, ← zpow_add] at h
      rw [mul_add, mul_one, add_comm]
      exact Setoid.trans' _ (hd a ht hjr hUr) h
    | pred q ih =>
      have h := N.traceSetoid_translate hκ (k ^ (d a * -(q : ℤ) - d a)) (hd a ht hjr hUr)
      rw [translateRegion_mul, ← zpow_add, sub_add_cancel] at h
      rw [mul_sub, mul_one]
      exact Setoid.trans' _ ih (Setoid.symm' _ h)
  refine Set.mem_biUnion (x := a) ⟨hr, hreg⟩ ⟨j % d a, ⟨Int.emod_nonneg j (hd0 a),
    Int.emod_lt_abs j (hd0 a)⟩, ?_⟩
  have h := N.traceSetoid_translate hκ (k ^ (j % d a)) (hper (j / d a))
  rw [translateRegion_mul, ← zpow_add, Int.emod_add_mul_ediv, e] at h
  exact Set.ext fun b => ⟨fun hb => Setoid.trans' M.traceSetoid (Setoid.symm' M.traceSetoid h) hb,
    fun hb => Setoid.trans' M.traceSetoid h hb⟩

variable {u : τ → Fin 4 → ZMod 2} (hu : IsVertexColour g x u)
  (hexact : ∀ c : τ × G → Fin 4 → Fin 4 → ZMod 2,
    IsEdgeCocycle (liftGluing g κ hκ) c → IsExactCocycle (liftGluing g κ hκ) c)
  (hplaced : IsEdgePlaced g κ)
  (hsurf : IsExactSurface (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
    ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)))

/-- A translate that shares the component stays in it. -/
theorem flagSetoid_of_translate {h : G} {a r : CellFlag (liftCoordinates G x) × ℕ}
    (ha : (N.lift hκ).IsTrace a.1 a.2) (hja : jumpsIn U (translateRegion h a))
    (hWa : flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) (f 0).1 a.1)
    (hr : flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) (f 0).1 (translate h r.1)) :
    flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) (f 0).1 r.1 := by
  have h₁ := (hB.flagSetoid_of_jump ((N.isTrace_translate hκ h a).2 ha) hja).1
  have h₂ := flagSetoid_translate hκ (hx := hx) h⁻¹
    (Setoid.trans' _ (Setoid.symm' _ h₁) hr)
  simp only [translateRegion, translate_inv_translate] at h₂
  exact Setoid.trans' _ hWa h₂

/-- The ends of a translate that shares an end. -/
theorem jumpsIn_translate_iff {h : G} {a s : CellFlag (liftCoordinates G x) × ℕ}
    (ha : (N.lift hκ).IsTrace a.1 a.2) (hja : jumpsIn U (translateRegion h a))
    (hs : (N.lift hκ).IsTrace s.1 s.2) :
    jumpsIn (fun r => U (translateRegion h r)) s ↔ (N.lift hκ).traceSetoid a s ∨
      (N.lift hκ).traceSetoid ((N.lift hκ).twin a) s := by
  have key : ∀ b c, (N.lift hκ).traceSetoid (translateRegion h b) (translateRegion h c) ↔
      (N.lift hκ).traceSetoid b c := fun b c => by
    refine ⟨fun hbc => ?_, N.traceSetoid_translate hκ h⟩
    have := N.traceSetoid_translate hκ h⁻¹ hbc
    rwa [translateRegion_inv_translateRegion, translateRegion_inv_translateRegion] at this
  show jumpsIn U (translateRegion h s) ↔ _
  rw [hB.jump_iff_of_jump ((N.isTrace_translate hκ h a).2 ha) hja
    ((N.isTrace_translate hκ h s).2 hs), key, N.twin_translate hκ, key]

include hplaced hsurf

/-- A translate with ends at ends or inside is inside. -/
theorem eq_true_of_translate {h : G} {a : CellFlag (liftCoordinates G x) × ℕ}
    (ha : (N.lift hκ).IsTrace a.1 a.2) (hja : jumpsIn U (translateRegion h a))
    (hWa : flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) (f 0).1 a.1)
    (hends : ∀ s, (N.lift hκ).IsTrace s.1 s.2 → jumpsIn (fun r => U (translateRegion h r)) s →
      jumpsIn U s ∨ U s = true)
    {r : CellFlag (liftCoordinates G x) × ℕ} (hr : U (translateRegion h r) = true) :
    U r = true := by
  have := hB.eq_false_of_disjoint (K := fun r => U (translateRegion h r) && !U r)
    (fun b c hbc => by
      simp only [hB.side.patch b c hbc, hB.side.patch _ _ (N.patchSetoid_translate hκ h hbc)])
    (fun b hb => by
      simp only [Bool.and_eq_true] at hb
      exact (N.isRegion_translate hκ h b).1 (hB.side.region _ hb.1))
    (fun b hb => by
      simp only [Bool.and_eq_true] at hb
      exact hB.flagSetoid_of_translate ha hja hWa (hB.supp _ hb.1))
    (fun s hs hjs => by
      by_contra hno
      have he := hends s hs
      simp only [jumpsIn, ne_eq] at hjs hno he
      revert hjs hno he
      cases U (translateRegion h s) <;> cases U (translateRegion h (s.1, s.2 + 1)) <;>
        cases U s <;> cases U (s.1, s.2 + 1) <;> simp)
    hplaced (k' := h⁻¹ * k * h⁻¹⁻¹)
    ((hB.side.finite.translate_image h⁻¹).mono (by
      rintro _ ⟨b, hb, rfl⟩
      simp only [Set.mem_ofPred_eq, Bool.and_eq_true] at hb
      exact ⟨translate h b.1, ⟨_, hb.1, rfl⟩, translate_inv_translate h b.1⟩))
    hsurf (fun b hb => by simpa using (Bool.and_eq_true_iff.1 hb).2) r
  simpa [hr] using this

/-- **Where translates share an end they have one side.** -/
theorem same {h : G} {a : CellFlag (liftCoordinates G x) × ℕ} (j : Bool)
    (ha : (N.lift hκ).IsTrace a.1 a.2) (hja : jumpsIn U a)
    (hja' : jumpsIn U (translateRegion h a)) :
    U (traceSide (translateRegion h a) j) = U (traceSide a j) := by
  have hle : ∀ r, U (translateRegion h r) = true → U r = true := fun r hr =>
    hB.eq_true_of_translate hplaced hsurf ha hja' (hB.flagSetoid_of_jump ha hja).1
      (fun s hs hjs => Or.inl ((hB.jump_iff_of_jump ha hja hs).2
        ((hB.jumpsIn_translate_iff ha hja' hs).1 hjs))) hr
  have h₁ := (jumpsIn_iff U a j).1 hja
  have h₂ := (jumpsIn_iff U (translateRegion h a) j).1 hja'
  have e₁ := hle (traceSide a j)
  have e₂ := hle (traceSide a (!j))
  change U (traceSide (translateRegion h a) j) = true → _ at e₁
  change U (traceSide (translateRegion h a) (!j)) = true → _ at e₂
  revert h₁ h₂ e₁ e₂
  cases U (traceSide a j) <;> cases U (traceSide a (!j)) <;>
    cases U (traceSide (translateRegion h a) j) <;>
    cases U (traceSide (translateRegion h a) (!j)) <;> simp

include hu hexact

/-- **No translate of a trace inside is an end.** -/
theorem inner (hinf : ∀ p, (N.lift hκ).IsTrace p.1 p.2 →
      {q | (N.lift hκ).traceSetoid p q}.Infinite) {h : G}
    {a : CellFlag (liftCoordinates G x) × ℕ} (ha : (N.lift hκ).IsTrace a.1 a.2)
    (hno : ¬ jumpsIn U a) (hUa : U a = true) : ¬ jumpsIn U (translateRegion h a) := by
  intro hja
  have hu' := isVertexColour_lift (hκ := hκ) hu
  set M := N.lift hκ
  have htr := (N.isTrace_translate hκ h a).2 ha
  have hWa := hB.supp a hUa
  -- the twin is inside
  have hWa' : flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) (f 0).1 (M.twin a).1 := by
    refine hB.flagSetoid_of_translate (r := M.twin a) ha hja hWa ?_
    have h₂ := (hB.flagSetoid_of_jump htr hja).2
    rw [N.twin_translate hκ] at h₂
    exact h₂
  have hm : middleColour (fun t : τ × G => u t.1) a =
      middleColour (fun t : τ × G => u t.1) (f 0) := by
    have e : middleColour (fun t : τ × G => u t.1) (translateRegion h a) =
        middleColour (fun t : τ × G => u t.1) a := rfl
    rw [← e]
    rcases (hB.jump htr).1 hja with e' | e'
    · exact (middleColour_congr hu' e').symm
    · exact ((middleColour_congr hu' e').symm).trans (middleColour_twin hu' (hB.line.isTrace 0))
  obtain ⟨hno', hUa'⟩ := band_twin hexact hu' (hB.line.isTrace 0) hB.side.patch
    (fun b hb => hB.jump hb) ha hm hWa hWa' hno hUa
  -- so the translated band is inside
  have hinside : ∀ s, M.IsTrace s.1 s.2 → jumpsIn (fun r => U (translateRegion h r)) s →
      ¬ jumpsIn U s ∧ U s = true := fun s hs hjs => by
    rcases (hB.jumpsIn_translate_iff ha hja hs).1 hjs with e | e
    exacts [hB.eq_true_of_inner hno hUa e, hB.eq_true_of_inner hno' hUa' e]
  have hle : ∀ r, U (translateRegion h r) = true → U r = true := fun r hr =>
    hB.eq_true_of_translate hplaced hsurf ha hja hWa
      (fun s hs hjs => Or.inr (hinside s hs hjs).2) hr
  -- with as many curves inside
  set I := {C | ∃ s, M.IsTrace s.1 s.2 ∧ ¬ jumpsIn U s ∧ U s = true ∧ M.traceClass s = C}
  have hI : I.Finite := hB.finite_innerClasses hinf
  let Φ : Set (CellFlag (liftCoordinates G x) × ℕ) → Set (CellFlag (liftCoordinates G x) × ℕ) :=
    fun C => translateRegion h ⁻¹' C
  have hΦ : Function.Injective Φ := fun C D e => Set.ext fun r => by
    have := Set.ext_iff.1 e (translateRegion h⁻¹ r)
    simpa [Φ, translateRegion_mul, translateRegion_one] using this
  have hsub : Φ '' I ⊆ I \ {M.traceClass a} := by
    rintro _ ⟨_, ⟨s, hs, hjs, hUs, rfl⟩, rfl⟩
    set s' := translateRegion h⁻¹ s with hs'
    have e : translateRegion h s' = s := by
      rw [hs', translateRegion_mul, mul_inv_cancel, translateRegion_one]
    have hst : M.IsTrace s'.1 s'.2 := (N.isTrace_translate hκ h⁻¹ s).2 hs
    have hclass : Φ (M.traceClass s) = M.traceClass s' := Set.ext fun r => by
      show M.traceSetoid s (translateRegion h r) ↔ M.traceSetoid s' r
      constructor
      · intro hr
        have := N.traceSetoid_translate hκ h⁻¹ hr
        rwa [translateRegion_inv_translateRegion] at this
      · intro hr
        have := N.traceSetoid_translate hκ h hr
        rwa [e] at this
    have hU₁ : U s' = true := hle s' (by rw [e]; exact hUs)
    have hU₂ : U (s'.1, s'.2 + 1) = true := hle _ (by
      have e' : translateRegion h (s'.1, s'.2 + 1) = (s.1, s.2 + 1) := by rw [← e]; rfl
      rw [e', ← (not_not.1 hjs : U s = U (s.1, s.2 + 1))]
      exact hUs)
    rw [hclass]
    refine ⟨⟨s', hst, fun hj => hj (hU₁.trans hU₂.symm), hU₁, rfl⟩, fun hC => hjs ?_⟩
    have hsa : M.traceSetoid a s' :=
      (Set.ext_iff.1 (Set.mem_singleton_iff.1 hC) s').1 (Setoid.refl' M.traceSetoid s')
    rw [← e]
    exact (jumpsIn_congr hB.side.patch (N.traceSetoid_translate hκ h hsa)).1 hja
  have hlt : (I \ {M.traceClass a}).ncard < I.ncard :=
    Set.ncard_sdiff_singleton_lt_of_mem ⟨a, ha, hno, hUa, rfl⟩ hI
  have hle' := Set.ncard_le_ncard hsub hI.sdiff
  rw [Set.ncard_image_of_injective _ hΦ] at hle'
  omega

end IsWallBand

end NormalSurfaces.Haken.Naming
