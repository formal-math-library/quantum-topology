/-
The two ends of a patch of periodic walls.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.WallLines

/-!
# A patch is a strip

In periodic walls a side of a line does not contain all translates of the line that keep the
wall, as it would contain two disjoint translated sides with the regions between the line and one
of them small.  So no patch ends at three lines: a translate of the first line on the patch's side
would leave the side beyond a third between two translates.  A patch with one end would be a small
side, so every patch has two ends.

## Main results

* `LowDimensionalTopology.Tower.Carried.exists_two_ends`: **a patch has exactly two ends**.
* `LowDimensionalTopology.Tower.Carried.not_wall_subset_of_pair`: two patches on two lines are no wall.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken

namespace LowDimensionalTopology.Tower.Carried

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  {N : Naming g hx} {hκ : ∀ f, κ f * κ (g.partner f) = 1}
  {ψ : CellFlag (liftCoordinates G x)} {K L H : Set (Site G x)} {p q r : Site G x}

variable (N hκ) in
/-- The patch of a region. -/
def patchSet (a : Site G x) : Set (Site G x) := {b | (N.lift hκ).patchSetoid a b}

/-- A patch is a wall set. -/
theorem isWallSet_patchSet {a : Site G x} (ha : a ∈ wallRegions N hκ ψ) :
    IsWallSet N hκ ψ (patchSet N hκ a) where
  patch _ _ h := ⟨fun h' => Setoid.trans' _ h' h,
    fun h' => Setoid.trans' _ h' (Setoid.symm' _ h)⟩
  subset b h := (isWallSet_wallRegions.patch a b h).1 ha

/-- A patch lies on one parity of sides. -/
theorem eq_of_patchSetoid_traceSide {j i : Bool}
    (h : (N.lift hκ).patchSetoid (traceSide p j) (traceSide q i)) : j = i := by
  have := (odd_traceSide p j).symm.trans (((N.lift hκ).odd_iff_of_patch h).trans
    (odd_traceSide q i))
  revert this
  cases j <;> cases i <;> simp

/-- Where a patch ends. -/
theorem mem_endSet_patchSet (hr : (N.lift hκ).IsTrace r.1 r.2) (j : Bool) :
    r ∈ endSet N hκ (patchSet N hκ (traceSide p j)) ↔
      (N.lift hκ).patchSetoid (traceSide p j) (traceSide r j) := by
  rw [mem_endSet_iff hr j]
  simp only [patchSet, Set.mem_ofPred_eq]
  have h : ¬ (N.lift hκ).patchSetoid (traceSide p j) (traceSide r (!j)) := fun h =>
    (Bool.self_ne_not j) (eq_of_patchSetoid_traceSide h)
  tauto

/-- Wall sets with the same ends are equal or complementary. -/
theorem IsWallSet.eq_or_eq_compl (hK : IsWallSet N hκ ψ K) (hL : IsWallSet N hκ ψ L)
    (h : ∀ r, (N.lift hκ).IsTrace r.1 r.2 → (r ∈ endSet N hκ K ↔ r ∈ endSet N hκ L)) :
    K = L ∨ K = wallRegions N hκ ψ \ L := by
  have hnone : ∀ r, r ∉ endSet N hκ (K \ L ∪ L \ K) := fun r hr => by
    have h' := h r hr.1
    simp only [endSet, Set.mem_ofPred_eq, hr.1, true_and] at h' hr
    simp only [Set.mem_union, Set.mem_sdiff] at hr
    tauto
  rcases ((hK.diff hL).union (hL.diff hK)).eq_empty_or_wall hnone with e | e
  · refine Or.inl (Set.ext fun a => ?_)
    have := Set.eq_empty_iff_forall_notMem.1 e a
    simp only [Set.mem_union, Set.mem_sdiff] at this
    tauto
  · refine Or.inr (Set.ext fun a => ?_)
    have := Set.ext_iff.1 e a
    simp only [Set.mem_union, Set.mem_sdiff] at this ⊢
    have hK' := @hK.subset a
    have hL' := @hL.subset a
    tauto

namespace IsLineSide

/-- A side moved by a translation that keeps the wall. -/
theorem translate (hK : IsLineSide N hκ ψ p K) {t : G}
    (ht : wallSetoid hx hκ ψ (Haken.translate t ψ)) :
    IsLineSide N hκ ψ (translateRegion t p) (translateRegion t⁻¹ ⁻¹' K) := by
  refine ⟨⟨fun a b h => hK.patch _ _ (N.patchSetoid_translate hκ t⁻¹ h), fun a ha => ?_⟩,
    fun r hr => ?_⟩
  · obtain ⟨hr, hW⟩ := hK.subset ha
    refine ⟨(N.isRegion_translate hκ t⁻¹ a).1 hr, ?_⟩
    have h := Setoid.trans' _ ht (wallSetoid_translate t hW)
    rwa [translateRegion, ← translate_mul, mul_inv_cancel, translate_one] at h
  · have hr' : (N.lift hκ).IsTrace (translateRegion t⁻¹ r).1 (translateRegion t⁻¹ r).2 :=
      (N.isTrace_translate hκ t⁻¹ r).2 hr
    have e : r ∈ endSet N hκ (translateRegion t⁻¹ ⁻¹' K) ↔
        translateRegion t⁻¹ r ∈ endSet N hκ K := by
      rw [mem_endSet_iff hr true, mem_endSet_iff hr' true]
      rfl
    rw [e, hK.endSet_eq _ hr']
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' := N.traceSetoid_translate hκ t h
      rwa [translateRegion_mul, mul_inv_cancel, translateRegion_one] at h'
    · have h' := N.traceSetoid_translate hκ t⁻¹ h
      rwa [translateRegion_inv_translateRegion] at h'

variable [Finite τ] (hP : IsPeriodicWalls N hκ)
include hP

/-- **Between a line and its translate lies no side of a line.** -/
theorem not_between (hp : (N.lift hκ).IsTrace p.1 p.2) {t : G}
    (ht : wallSetoid hx hκ p.1 (Haken.translate t p.1))
    (hne : ¬ (N.lift hκ).traceSetoid p (translateRegion t p))
    (hK : IsLineSide N hκ ψ p K) (hL : IsLineSide N hκ ψ (translateRegion t p) L) (hLK : L ⊆ K)
    (hr : (N.lift hκ).IsTrace r.1 r.2) (hH : IsLineSide N hκ ψ r H) (hHK : H ⊆ K)
    (hHL : Disjoint H L) : False := by
  have hp' : (N.lift hκ).IsTrace (translateRegion t p).1 (translateRegion t p).2 :=
    (N.isTrace_translate hκ t p).2 hp
  obtain ⟨k, U, hU, hfin, hUend⟩ := exists_band hP hp (hK.wall hp) ht hne
  have hpL : ∀ j, traceSide p j ∉ L := by
    intro j h
    have h' := (hL.mem_iff_not hp (fun h => hne (Setoid.symm' _ h)) j (!j)).1 h
    exact (hK.mem_not_iff hp j).1 (hLK h') (hLK h)
  have hend : ∀ a, (N.lift hκ).IsTrace a.1 a.2 →
      (a ∈ endSet N hκ (K \ L) ↔ a ∈ endSet N hκ U) := by
    intro a ha
    rw [hUend a ha, mem_endSet_iff ha true]
    simp only [Set.mem_sdiff, Bool.not_true]
    by_cases h₁ : (N.lift hκ).traceSetoid p a
    · have e : ∀ j, traceSide a j ∉ L := fun j h' =>
        hpL j ((hL.mem_iff_of_traceSetoid h₁ j).2 h')
      have h2 := (mem_endSet_iff ha true).1 ((hK.endSet_eq a ha).2 h₁)
      simp only [Bool.not_true] at h2
      simp [e, h₁, h2]
    by_cases h₂ : (N.lift hκ).traceSetoid (translateRegion t p) a
    · have h2 := (mem_endSet_iff ha true).1 ((hL.endSet_eq a ha).2 h₂)
      simp only [Bool.not_true] at h2
      have h3 := hK.mem_iff_not ha h₁ true false
      have e : ∀ j, traceSide a j ∈ L → traceSide a j ∈ K := fun j h' => hLK h'
      have e1 := e true
      have e2 := e false
      simp only [h₁, h₂, or_true, iff_true]
      tauto
    · have h3 := hK.mem_iff_not ha h₁ true false
      have h4 := hL.mem_iff_not ha h₂ true false
      simp [h₁, h₂, h3, h4]
  rcases (hK.toIsWallSet.diff hL.toIsWallSet).eq_or_eq_compl hU hend with e | e
  · exact hH.not_hasFiniteOrbits hr hP k (hfin.mono (Set.image_mono (e ▸ fun a ha =>
      ⟨hHK ha, Set.disjoint_left.1 hHL ha⟩)))
  · refine hK.compl.not_hasFiniteOrbits hp hP k (hfin.mono (Set.image_mono fun a ha => ?_))
    have := Set.ext_iff.1 e a
    simp only [Set.mem_sdiff] at this ha
    tauto

/-- **A side does not contain all translates of its line.** -/
theorem exists_translate_out (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hK : IsLineSide N hκ p.1 p K) :
    ∃ t, wallSetoid hx hκ p.1 (Haken.translate t p.1) ∧
      ¬ (N.lift hκ).traceSetoid p (translateRegion t p) ∧
      traceSide (translateRegion t p) true ∉ K := by
  classical
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  -- two further translates of the line
  have hthree : ∀ q, ∃ u, wallSetoid hx hκ p.1 (Haken.translate u p.1) ∧
      ¬ (N.lift hκ).traceSetoid p (translateRegion u p) ∧
      ¬ (N.lift hκ).traceSetoid q (translateRegion u p) := by
    intro q
    by_contra hq
    simp only [not_exists, not_and, not_not] at hq
    obtain ⟨k, -, hbig, hsmall⟩ := hasFiniteOrbits_of_pair hP hp (q := q)
      (K := wallRegions N hκ p.1) (fun a ha => ha.1) fun a ha u hu => by
        have hu' : wallSetoid hx hκ p.1 (Haken.translate u p.1) :=
          wallSetoid_translate_self u (Setoid.symm' _ ha.2)
            (Setoid.trans' _ (Setoid.symm' _ ha.2) hu.2)
        exact ⟨hu', or_iff_not_imp_left.2 (hq u hu')⟩
    exact hbig (hsmall.mono fun χ hχ =>
      ⟨(χ, flagHeight ((N.lift hκ).names 0) χ), ⟨(N.lift hκ).isRegion_flagHeight 0 χ, hχ⟩, rfl⟩)
  obtain ⟨t, htW, ht, -⟩ := hthree p
  obtain ⟨u, huW, hu, htu⟩ := hthree (translateRegion t p)
  have hinv : ∀ a : G, wallSetoid hx hκ p.1 (Haken.translate a p.1) →
      wallSetoid hx hκ p.1 (Haken.translate a⁻¹ p.1) := fun a ha => by
    have h := wallSetoid_translate a⁻¹ ha
    rw [translate_inv_translate] at h
    exact Setoid.symm' _ h
  -- translates of the other side lie on this side, apart
  let S : G → Set (Site G x) := fun a => translateRegion a⁻¹ ⁻¹' (wallRegions N hκ p.1 \ K)
  have hS : ∀ a, wallSetoid hx hκ p.1 (Haken.translate a p.1) →
      IsLineSide N hκ p.1 (translateRegion a p) (S a) := fun a ha => hK.compl.translate ha
  have htr : ∀ a, (N.lift hκ).IsTrace (translateRegion a p).1 (translateRegion a p).2 :=
    fun a => (N.isTrace_translate hκ a p).2 hp
  have hout : ∀ a b, wallSetoid hx hκ p.1 (Haken.translate a p.1) →
      wallSetoid hx hκ p.1 (Haken.translate b p.1) →
      ¬ (N.lift hκ).traceSetoid (translateRegion a p) (translateRegion b p) →
      traceSide (translateRegion b p) true ∉ S a := by
    intro a b ha hb hab h
    have hab' : ¬ (N.lift hκ).traceSetoid p (translateRegion (a⁻¹ * b) p) := fun h' => hab (by
      have h'' := N.traceSetoid_translate hκ a h'
      rwa [translateRegion_mul, mul_inv_cancel_left] at h'')
    have hW : wallSetoid hx hκ p.1 (Haken.translate (a⁻¹ * b) p.1) := by
      rw [translate_mul]
      exact Setoid.trans' _ (hinv a ha) (wallSetoid_translate a⁻¹ hb)
    have e := hno _ hW hab'
    rw [← translateRegion_mul] at e
    exact h.2 e
  have hsub : ∀ a, wallSetoid hx hκ p.1 (Haken.translate a p.1) →
      ¬ (N.lift hκ).traceSetoid p (translateRegion a p) → S a ⊆ K := by
    intro a ha hne
    have h1 : traceSide p true ∉ S a := by
      have := hout a 1 ha (by rw [translate_one])
        (by rw [translateRegion_one]; exact fun h => hne (Setoid.symm' _ h))
      rwa [translateRegion_one] at this
    refine ((hS a ha).subset_or_disjoint (htr a) hp hK (fun h => hne (Setoid.symm' _ h))
      h1).resolve_right fun hd => ?_
    have hin : ∀ j, traceSide (translateRegion a p) j ∈ K := fun j =>
      (hK.mem_iff_not (htr a) hne j true).2 (hno a ha hne)
    by_cases h' : traceSide (translateRegion a p) true ∈ S a
    · exact Set.disjoint_left.1 hd h' (hin _)
    · exact Set.disjoint_left.1 hd (((hS a ha).mem_not_iff (htr a) true).2 h') (hin _)
  refine not_between hP hp htW ht hK (hS t htW) (hsub t htW ht) (htr u) (hS u huW)
    (hsub u huW hu) ?_
  refine ((hS u huW).subset_or_disjoint (htr u) (htr t) (hS t htW)
    (fun h => htu (Setoid.symm' _ h)) (hout u t huW htW fun h => htu (Setoid.symm' _ h))
    ).resolve_left fun hle => ?_
  have h' := hout t u htW huW htu
  by_cases hj : traceSide (translateRegion u p) true ∈ S u
  · exact h' (hle hj)
  · exact h' (((hS t htW).mem_iff_not (htr u) htu _ _).1
      (hle (((hS u huW).mem_not_iff (htr u) true).2 hj)))

end IsLineSide

variable [Finite τ] (hP : IsPeriodicWalls N hκ)
include hP

omit [Finite τ] in
/-- The side of a line without a region of the wall off it. -/
theorem exists_lineSide_notMem (hW : wallSetoid hx hκ ψ p.1) (a : Site G x) :
    ∃ K, IsLineSide N hκ ψ p K ∧ a ∉ K := by
  obtain ⟨K, hK⟩ := exists_lineSide hP hW
  by_cases h : a ∈ K
  exacts [⟨_, hK.compl, fun h' => h'.2 h⟩, ⟨K, hK, h⟩]

/-- No patch ends at three lines. -/
theorem not_three_ends {j : Bool} (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hq : (N.lift hκ).IsTrace q.1 q.2) (hr : (N.lift hκ).IsTrace r.1 r.2)
    (hpq : (N.lift hκ).patchSetoid (traceSide p j) (traceSide q j))
    (hpr : (N.lift hκ).patchSetoid (traceSide p j) (traceSide r j))
    (h₁ : ¬ (N.lift hκ).traceSetoid p q) (h₂ : ¬ (N.lift hκ).traceSetoid p r)
    (h₃ : ¬ (N.lift hκ).traceSetoid q r) : False := by
  set a := traceSide p j
  have ha : a ∈ wallRegions N hκ p.1 := traceSide_mem_wallRegions hp (Setoid.refl' _ _) j
  have hWq : wallSetoid hx hκ p.1 q.1 :=
    Naming.flagSetoid_of_patchSetoid (a := a) (b := traceSide q j) hpq
  have hWr : wallSetoid hx hκ p.1 r.1 :=
    Naming.flagSetoid_of_patchSetoid (a := a) (b := traceSide r j) hpr
  obtain ⟨K, hK, haK⟩ := exists_lineSide_notMem hP (p := p) (Setoid.refl' _ _) a
  obtain ⟨Q, hQ, haQ⟩ := exists_lineSide_notMem hP hWq a
  obtain ⟨R, hR, haR⟩ := exists_lineSide_notMem hP hWr a
  obtain ⟨t, htW, ht, htK⟩ := hK.exists_translate_out hP hp
  set b := translateRegion t p
  have hb : (N.lift hκ).IsTrace b.1 b.2 := (N.isTrace_translate hκ t p).2 hp
  obtain ⟨L, hL, haL⟩ := exists_lineSide_notMem hP (p := b) htW a
  -- all lines of the patch stay off the sides beyond the others
  have off : ∀ {c d : Site G x} {M : Set (Site G x)}, IsLineSide N hκ p.1 c M → a ∉ M →
      (N.lift hκ).IsTrace d.1 d.2 → (N.lift hκ).patchSetoid a (traceSide d j) →
      ¬ (N.lift hκ).traceSetoid c d → ∀ i, traceSide d i ∉ M := fun hM haM hd had hcd i h =>
    haM ((hM.patch _ _ had).2 ((hM.mem_iff_not hd hcd i j).1 h))
  have hself : (N.lift hκ).patchSetoid a (traceSide p j) := Setoid.refl' _ _
  have exSide : ∀ {c : Site G x} {M : Set (Site G x)}, IsLineSide N hκ p.1 c M →
      (N.lift hκ).IsTrace c.1 c.2 → ∃ i, traceSide c i ∈ M := fun {c M} hM hc =>
    (em (traceSide c true ∈ M)).elim (fun h => ⟨_, h⟩)
      fun h => ⟨!true, (hM.mem_not_iff hc true).2 h⟩
  set V := wallRegions N hκ p.1 \ K
  have hV : IsLineSide N hκ p.1 p V := hK.compl
  have inV : ∀ {c : Site G x} {M : Set (Site G x)}, IsLineSide N hκ p.1 c M → a ∉ M →
      (N.lift hκ).IsTrace c.1 c.2 → ¬ (N.lift hκ).traceSetoid p c → traceSide c true ∉ K →
      M ⊆ V := by
    intro c M hM haM hc hpc hcK
    refine (hM.subset_or_disjoint hc hp hV (fun h => hpc (Setoid.symm' _ h))
      (off hM haM hp hself (fun h => hpc (Setoid.symm' _ h)) true)).resolve_right fun hd => ?_
    obtain ⟨i, hi⟩ := exSide hM hc
    exact Set.disjoint_left.1 hd hi ⟨hM.subset hi, fun h =>
      hcK ((hK.mem_iff_not hc hpc i true).1 h)⟩
  have hLV : L ⊆ V := inV hL haL hb ht htK
  obtain ⟨c, M, hc, hM, haM, hac, hpc, hbc, hbM⟩ : ∃ (c : Site G x) (M : Set (Site G x)),
      (N.lift hκ).IsTrace c.1 c.2 ∧ IsLineSide N hκ p.1 c M ∧ a ∉ M ∧
      (N.lift hκ).patchSetoid a (traceSide c j) ∧ ¬ (N.lift hκ).traceSetoid p c ∧
      ¬ (N.lift hκ).traceSetoid b c ∧ traceSide b true ∉ M := by
    by_cases e : (N.lift hκ).traceSetoid q b
    · exact ⟨r, R, hr, hR, haR, hpr, h₂, fun h => h₃ (Setoid.trans' _ e h),
        fun h => off hR haR hq hpq (fun h' => h₃ (Setoid.symm' _ h')) true
          ((hR.mem_iff_of_traceSetoid e true).2 h)⟩
    · by_cases hin : traceSide b true ∈ Q
      · refine ⟨r, R, hr, hR, haR, hpr, h₂, fun h => ?_, fun h => ?_⟩
        · exact off hQ haQ hr hpr h₃ true ((hQ.mem_iff_of_traceSetoid h true).1 hin)
        · rcases hQ.subset_or_disjoint hq hr hR h₃ (off hQ haQ hr hpr h₃ true) with hd | hd
          · obtain ⟨i, hi⟩ := exSide hQ hq
            exact off hR haR hq hpq (fun h' => h₃ (Setoid.symm' _ h')) i (hd hi)
          · exact Set.disjoint_left.1 hd hin h
      · exact ⟨q, Q, hq, hQ, haQ, hpq, h₁, fun h => e (Setoid.symm' _ h), hin⟩
  refine IsLineSide.not_between hP hp htW ht hV hL hLV hc hM
    (inV hM haM hc hpc fun h => haK ((hK.patch _ _ hac).2 ((hK.mem_iff_not hc hpc true j).1 h))) ?_
  refine (hM.subset_or_disjoint hc hb hL (fun h => hbc (Setoid.symm' _ h)) hbM
    ).resolve_left fun hle => ?_
  obtain ⟨i, hi⟩ := exSide hM hc
  exact off hL haL hc hac hbc i (hle hi)

/-- **A patch has exactly two ends.** -/
theorem exists_two_ends (hp : (N.lift hκ).IsTrace p.1 p.2) (j : Bool) :
    ∃ q, (N.lift hκ).IsTrace q.1 q.2 ∧
      (N.lift hκ).patchSetoid (traceSide p j) (traceSide q j) ∧
      ¬ (N.lift hκ).traceSetoid p q ∧
      ∀ r, (N.lift hκ).IsTrace r.1 r.2 →
        (N.lift hκ).patchSetoid (traceSide p j) (traceSide r j) →
        (N.lift hκ).traceSetoid p r ∨ (N.lift hκ).traceSetoid q r := by
  by_cases h : ∃ q, (N.lift hκ).IsTrace q.1 q.2 ∧
      (N.lift hκ).patchSetoid (traceSide p j) (traceSide q j) ∧ ¬ (N.lift hκ).traceSetoid p q
  · obtain ⟨q, hq, hpq, hne⟩ := h
    refine ⟨q, hq, hpq, hne, fun r hr hpr => ?_⟩
    by_contra hno
    exact not_three_ends hP hp hq hr hpq hpr hne (fun h => hno (Or.inl h))
      fun h => hno (Or.inr h)
  exfalso
  simp only [not_exists, not_and, not_not] at h
  have ha := traceSide_mem_wallRegions hp (Setoid.refl' (wallSetoid hx hκ) p.1) j
  have hside : IsLineSide N hκ p.1 p (patchSet N hκ (traceSide p j)) :=
    ⟨isWallSet_patchSet ha, fun r hr => (mem_endSet_patchSet hr j).trans
      ⟨h r hr, fun e => (N.lift hκ).patchSetoid_traceSide e j⟩⟩
  obtain ⟨k, -, -, hsmall⟩ := hasFiniteOrbits_of_pair hP hp (q := p)
    (K := patchSet N hκ (traceSide p j)) (fun a ha => (hside.subset ha).1) fun a ha t hta => by
      have h' : (N.lift hκ).patchSetoid (traceSide p j) (traceSide (translateRegion t p) j) :=
        Setoid.trans' _ hta (N.patchSetoid_translate hκ t (Setoid.symm' _ ha))
      exact ⟨Naming.flagSetoid_of_patchSetoid (a := traceSide p _)
        (b := traceSide (translateRegion t p) _) h',
        Or.inl (h _ ((N.isTrace_translate hκ t p).2 hp) h')⟩
  exact hside.not_hasFiniteOrbits hp hP k hsmall

/-- **Two patches on two lines are no wall.** -/
theorem not_wall_subset_of_pair {i j : Bool} (hij : i ≠ j) (hp : (N.lift hκ).IsTrace p.1 p.2)
    (hi : ∀ r, (N.lift hκ).IsTrace r.1 r.2 →
      (N.lift hκ).patchSetoid (traceSide p i) (traceSide r i) →
      (N.lift hκ).traceSetoid p r ∨ (N.lift hκ).traceSetoid q r)
    (hj : ∀ r, (N.lift hκ).IsTrace r.1 r.2 →
      (N.lift hκ).patchSetoid (traceSide p j) (traceSide r j) →
      (N.lift hκ).traceSetoid p r ∨ (N.lift hκ).traceSetoid q r) :
    ¬ wallRegions N hκ p.1 ⊆
      patchSet N hκ (traceSide p i) ∪ patchSet N hκ (traceSide p j) := by
  intro hsub
  have odd : ∀ {a : Site G x} {k : Bool}, a ∈ patchSet N hκ (traceSide p k) →
      (Odd a.2 ↔ k = true) := fun h =>
    ((N.lift hκ).odd_iff_of_patch h).symm.trans (odd_traceSide p _)
  have hmem : ∀ k, patchSet N hκ (traceSide p k) ⊆ wallRegions N hκ p.1 := fun k =>
    (isWallSet_patchSet (traceSide_mem_wallRegions hp (Setoid.refl' _ _) k)).subset
  have hends : ∀ k, (k = i ∨ k = j) → ∀ r, (N.lift hκ).IsTrace r.1 r.2 →
      (N.lift hκ).patchSetoid (traceSide p k) (traceSide r k) →
      (N.lift hκ).traceSetoid p r ∨ (N.lift hκ).traceSetoid q r := by
    rintro k (rfl | rfl)
    exacts [hi, hj]
  obtain ⟨k, -, hbig, hsmall⟩ := hasFiniteOrbits_of_pair hP hp (q := q)
    (K := patchSet N hκ (traceSide p i) ∪ patchSet N hκ (traceSide p j))
    (fun a ha => ha.elim (fun h => (hmem i h).1) fun h => (hmem j h).1) fun a ha t hta => by
      have hk : ∃ k, (k = i ∨ k = j) ∧ a ∈ patchSet N hκ (traceSide p k) ∧
          translateRegion t a ∈ patchSet N hκ (traceSide p k) := by
        rcases ha with ha | ha <;> rcases hta with hta | hta
        · exact ⟨i, Or.inl rfl, ha, hta⟩
        · exact absurd ((odd ha).symm.trans (show
            Odd a.2 ↔ j = true from odd (a := translateRegion t a) hta))
            (by revert hij; cases i <;> cases j <;> simp)
        · exact absurd ((odd ha).symm.trans (show
            Odd a.2 ↔ i = true from odd (a := translateRegion t a) hta))
            (by revert hij; cases i <;> cases j <;> simp)
        · exact ⟨j, Or.inr rfl, ha, hta⟩
      obtain ⟨k, hk, hak, htak⟩ := hk
      have h' : (N.lift hκ).patchSetoid (traceSide p k) (traceSide (translateRegion t p) k) :=
        Setoid.trans' _ htak (N.patchSetoid_translate hκ t (Setoid.symm' _ hak))
      exact ⟨Naming.flagSetoid_of_patchSetoid (a := traceSide p _)
        (b := traceSide (translateRegion t p) _) h',
        hends k hk _ ((N.isTrace_translate hκ t p).2 hp) h'⟩
  exact hbig (hsmall.mono fun χ hχ => ⟨(χ, flagHeight ((N.lift hκ).names 0) χ),
    hsub ⟨(N.lift hκ).isRegion_flagHeight 0 χ, hχ⟩, rfl⟩)

end LowDimensionalTopology.Tower.Carried
