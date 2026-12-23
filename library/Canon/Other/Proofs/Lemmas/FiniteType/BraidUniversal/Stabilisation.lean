import Canon.Other.Proofs.Braid.Markov
import Canon.Other.Proofs.Lemmas.Braid.Artin.Combing
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.GlueInsertion
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Trace
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.ZigzagReduction
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.KinkBlocks

/-!
# The closed series of a stabilised braid

Modulo the relations of caps and cups, the series of the closed stabilisation of a braid is that
of the braid with the associator of a zigzag put on the three strands of the new kink.

## Main definitions

* `Canon.FiniteType.StrandBlocks.kinkSeries`: the value of that zigzag on the circle.

## Main results

* `Canon.FiniteType.StrandBlocks.closureSeries_stabilization`: stabilising, with either sign,
  multiplies the series of a closed braid by `kinkSeries`.
-/

noncomputable section

namespace Canon.FiniteType.StrandBlocks

open HorizontalChordAlgebra GradedCompletion StrandLoop BraidGroup

variable {R : Type*} [CommRing R] {m n : ℕ} {a b : Fin m}

/-- Renumbering carries the relations of a cap to those of the moved cap. -/
theorem strandMap_symm_mem_capSubmodule (σ : Equiv.Perm (Fin m)) {u : HorizontalChordAlgebra R m}
    (hu : u ∈ capSubmodule (R := R) a b) :
    strandMap (fun s => some (σ.symm s)) u ∈ capSubmodule (R := R) (σ a) (σ b) := by
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, hp, c, hc, z, rfl⟩ := hy
    rw [map_mul, map_mul]
    exact Submodule.subset_span ⟨_, strandMap_symm_mem_chordsInside σ (avoiding_image σ) hp,
      _, strandMap_symm_joinRelators σ hc, _, rfl⟩
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu

variable {u v : gradedCompletion (degree R m)}

/-- Renumbering keeps a congruence at a cap. -/
theorem CapEq.relabel (h : CapEq a b u v) (σ : Equiv.Perm (Fin m)) :
    CapEq (σ a) (σ b) (StrandBlocks.relabel σ u) (StrandBlocks.relabel σ v) := fun k => by
  rw [relabel_component, relabel_component, ← map_sub]
  exact strandMap_symm_mem_capSubmodule σ (h k)

/-- Renumbering keeps a congruence at a cup. -/
theorem CupEq.relabel (h : CupEq a b u v) (σ : Equiv.Perm (Fin m)) :
    CupEq (σ a) (σ b) (StrandBlocks.relabel σ u) (StrandBlocks.relabel σ v) := fun k => by
  rw [relabel_component, relabel_component, ← map_sub]
  exact strandMap_symm_mem_cupSubmodule σ (h k)

/-- The regroupings below the places before a place, moved by a permutation, avoid the cup of
that place. -/
theorem relabel_antipode_topPrefix_mem_avoiding {Φ : FreeSeries R (Fin 2)}
    (π : Equiv.Perm (Fin n)) {j : ℕ} {x : Fin n} (hx : j ≤ x) :
    relabel (besidePerm π) (antipodeSeries (topPrefix Φ j)) ∈
      seriesInside (R := R) (avoiding (braidStrand (π x)) (returnStrand x)) := fun k => by
  rw [relabel_component, component_antipodeSeries]
  have hav := avoiding_image (a := braidStrand x) (b := returnStrand x) (besidePerm π)
  rw [besidePerm_braidStrand, besidePerm_returnStrand] at hav
  exact strandMap_symm_mem_chordsInside _ hav
    (antipode_mem_chordsInside (topPrefix_mem_avoiding hx k))

section StabilisedSeries

variable [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)}

variable (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- The zigzag of a stabilised braid: the closed series of the stabilisation is, modulo caps and
cups, the closed series of the braid times the associator of the three strands of the kink. -/
theorem sideEq_stabilization (hn : 0 < n) (f : BraidGroup n) (positive : Bool) :
    let π := toPerm (stabilization hn f positive)
    SideEq π
      (topSeries Φ * beside (braidSeries hΦ (stabilization hn f positive)) *
        relabel (besidePerm π) (bottomSeries Φ))
      (topPrefix Φ n * beside (braidSeries hΦ (inclusion n.le_succ f)) *
        assoc {braidStrand (π (Fin.last n))} {returnStrand (Fin.last n)}
          {braidStrand (Fin.last n)} Φ *
        relabel (besidePerm π) (antipodeSeries (topPrefix Φ n))) := by
  intro π
  let i : Fin (n + 1 - 1) := ⟨n - 1, by omega⟩
  let c : ℤ := if positive then 1 else -1
  have hc : c = 1 ∨ c = -1 := by cases positive <;> simp [c]
  set y := left i with hy
  set x := right i with hx
  have hxlast : x = Fin.last n := by ext; simp [x, i, right]; omega
  have hxy : x ≠ y := by simp [x, y, left, right, Fin.ext_iff]
  set π₁ := toPerm (inclusion n.le_succ f) with hπ₁
  set P := besidePerm π₁
  set s := besidePerm (Equiv.swap y x)
  have hπ : π = π₁ * Equiv.swap y x := by
    cases positive <;> simp [π, π₁, stabilization, x, y, i]
  have hseries : braidSeries hΦ (stabilization hn f positive) =
      braidSeries hΦ (inclusion n.le_succ f) * relabel π₁ (crossing Φ i c) := by
    cases positive
    · simp [stabilization, braidSeries_mul, braidSeries_inv_σ, π₁, i, c]
    · simp [stabilization, braidSeries_mul, braidSeries_σ, π₁, i, c]
  have hP : besidePerm π = P * s := by
    refine Equiv.ext fun t => Fin.addCases (fun k => ?_) (fun k => ?_) t
    · simp [P, s, hπ]
    · simp [P, s, -Fin.natAdd_eq_addNat]
  have hfix : π₁ x = x := by rw [hxlast]; exact toPerm_inclusion_last n f
  -- the last regrouping above passes the braid
  set F := beside (braidSeries hΦ (inclusion n.le_succ f))
  have hF : F ∈ seriesInside (R := R) (braidBlock (Finset.Iio x)) := by
    simp only [F, beside, braidSeries_inclusion, strandMapSeries_strandMapSeries]
    refine strandMapSeries_mem_seriesInside _ (fun t => ?_) _
    refine Fin.addCases (fun k hk => ?_) (fun k hk => ?_) t
    · simp only [besideMap, firstStrands, Fin.addCases_left, Option.bind_some] at hk
      rw [braidStrand_mem_braidBlock, Finset.mem_Iio, hxlast, Fin.lt_def]
      by_contra h
      exact hk (dif_neg (by simpa using h))
    · exact absurd (by simp [besideMap, -Fin.natAdd_eq_addNat]) hk
  have hcomm : F * capAssoc Φ x = capAssoc Φ x * F :=
    (commute_assoc_of_mem hF (Or.inl le_rfl) (by simp) (by simp [-Fin.natAdd_eq_addNat])
      (by simpa using braidStrand_ne_returnStrand x x)).eq
  have hPcap : relabel P (capAssoc Φ x) = capAssoc Φ x := by
    have hmap : (braidBlock (Finset.Iio x)).map P.toEmbedding = braidBlock (Finset.Iio x) := by
      have hI : (Finset.Iio x).map π₁.toEmbedding = Finset.Iio x := by
        ext k
        rw [Finset.mem_map_equiv, Finset.mem_Iio, Finset.mem_Iio, hxlast,
          Fin.lt_last_iff_ne_last, Fin.lt_last_iff_ne_last, ne_eq, ne_eq, Equiv.symm_apply_eq,
          ← hxlast, hfix]
      conv_rhs => rw [← hI]
      simp only [braidBlock, Finset.map_map]
      congr 1
      ext k
      simp [P]
    simp [capAssoc, relabel_assoc, hmap, P, hfix, -Fin.natAdd_eq_addNat]
  have htop : topSeries (n := n + 1) Φ = topPrefix Φ n * capAssoc Φ x := by
    rw [← topPrefix_self, topPrefix_succ Φ n.lt_succ_self, hxlast]
    rfl
  have hbot : bottomSeries (n := n + 1) Φ =
      cupAssoc Φ x * antipodeSeries (topPrefix Φ n) := by
    rw [← antipodeSeries_topSeries hΦ, htop, antipodeSeries_mul, capAssoc,
      antipodeSeries_assoc hΦ (by simp) (by simp [-Fin.natAdd_eq_addNat])
        (by simpa using braidStrand_ne_returnStrand x x)]
    rfl
  have hyx : (y : ℕ) + 1 = x := rfl
  have hIio : Finset.Iio x = Finset.Iio y ∪ {y} := by
    ext k
    simp only [Finset.mem_Iio, Finset.mem_union, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff]
    omega
  have hblock : braidBlock (Finset.Iio x) = braidBlock (Finset.Iio y) ∪ {braidStrand y} := by
    rw [hIio]; simp [braidBlock]
  have hscup : relabel s (cupAssoc Φ x) = assoc {returnStrand x} {braidStrand y}
      (braidBlock (Finset.Iio y) ∪ {braidStrand x}) Φ := by
    have hfixed : (braidBlock (Finset.Iio y)).map s.toEmbedding = braidBlock (Finset.Iio y) := by
      simp only [braidBlock, Finset.map_map]
      refine (Finset.map_eq_image _ _).trans ((Finset.image_congr fun k hk => ?_).trans
        (Finset.map_eq_image _ _).symm)
      simp only [Finset.coe_Iio, Set.mem_Iio] at hk
      simp [s, Equiv.swap_apply_of_ne_of_ne hk.ne (hk.trans
        (show y < x by simp [x, y, left, right, Fin.lt_def])).ne]
    simp [cupAssoc, relabel_assoc, hblock, hfixed, s,
      -Fin.natAdd_eq_addNat]
  set A := topPrefix Φ n * F with hA
  set B := relabel (besidePerm π) (antipodeSeries (topPrefix (n := n + 1) Φ n)) with hB
  set M := capAssoc Φ x * beside (crossing Φ i c) * relabel s (cupAssoc Φ x)
  have hlhs : topSeries Φ * beside (braidSeries hΦ (stabilization hn f positive)) *
      relabel (besidePerm π) (bottomSeries Φ) = A * relabel P M * B := by
    rw [hseries, map_mul, beside_relabel, htop, hbot]
    simp only [A, B, M, P, map_mul, hP, ← relabel_relabel, hPcap, F] at hcomm ⊢
    simp only [mul_assoc]
    rw [← mul_assoc (capAssoc Φ x) (beside (braidSeries hΦ (inclusion n.le_succ f))), ← hcomm,
      mul_assoc]
  have havoid : A ∈ seriesInside (R := R) (avoiding (braidStrand x) (returnStrand x)) := by
    refine mul_mem (topPrefix_mem_avoiding (by rw [hxlast]; simp))
      (seriesInside_mono (fun t ht => ?_) hF)
    obtain ⟨k, hk, rfl⟩ := mem_braidBlock.1 ht
    exact (mem_avoiding _ _).2 ⟨fun e => (Finset.mem_Iio.1 hk).ne (Fin.castAdd_injective _ _ e),
      braidStrand_ne_returnStrand _ _⟩
  have hPy : π x = π₁ y := by rw [hπ]; simp
  have hPx : P (braidStrand x) = braidStrand x := by simp [P, hfix]
  have hPw : P (returnStrand x) = returnStrand x := besidePerm_returnStrand _ _
  have hPb : P (braidStrand y) = braidStrand (π x) := by simp [P, hPy]
  have hB' : B ∈ seriesInside (R := R) (avoiding (braidStrand (π x)) (returnStrand x)) :=
    relabel_antipode_topPrefix_mem_avoiding π (by rw [hxlast]; simp)
  let G : gradedCompletion (degree R (n + 1 + (n + 1))) →
      gradedCompletion (degree R (n + 1 + (n + 1))) → Prop :=
    fun z w => SideEq π (A * relabel P z * B) w
  have key := zigzag_reduction hΦ G (x := braidStrand x) (y := braidStrand y)
    (x' := returnStrand x) (L := braidBlock (Finset.Iio y))
    (fun e => hxy (Fin.castAdd_injective _ _ e)) (braidStrand_ne_returnStrand _ _)
    (braidStrand_ne_returnStrand _ _)
    (by rw [braidStrand_mem_braidBlock, Finset.mem_Iio, Fin.lt_def]; omega)
    (by simp)
    (by simp [-Fin.natAdd_eq_addNat]) hc ?_ ?_
  · have hM : M = assoc (braidBlock (Finset.Iio y) ∪ {braidStrand y}) {braidStrand x}
        {returnStrand x} Φ *
        (assoc {braidStrand x} {braidStrand y} (braidBlock (Finset.Iio y)) Φ *
          halfBraid {braidStrand y} {braidStrand x} c *
          assoc (braidBlock (Finset.Iio y)) {braidStrand x} {braidStrand y} Φ) *
        assoc {returnStrand x} {braidStrand y}
          (braidBlock (Finset.Iio y) ∪ {braidStrand x}) Φ := by
      simp only [M, beside_crossing, blockCrossing, hscup, capAssoc, hblock, x, y]
    have hZ : relabel P (assoc {braidStrand y} {returnStrand x} {braidStrand x} Φ) =
        assoc {braidStrand (π x)} {returnStrand x} {braidStrand x} Φ := by
      simp only [relabel_assoc, Finset.map_singleton, Equiv.coe_toEmbedding, hPb, hPw, hPx]
    rw [← hM] at key
    rw [hlhs, ← hxlast]
    refine (congrFun key _).mpr ?_
    simp only [G, hZ]
    exact fun k => by simp
  · intro u v h
    have h' : SideEq π (A * relabel P u * B) (A * relabel P v * B) := by
      have := ((h.relabel P).mul_left (by rwa [hPx, hPw])).mul_right B
      rw [hPx, hPw] at this
      exact this.topEq.sideEq
    exact funext fun w => propext ⟨fun e => h'.symm.trans e, fun e => h'.trans e⟩
  · intro u v h
    have h' : SideEq π (A * relabel P u * B) (A * relabel P v * B) := fun k => by
      have h₁ : CupEq (braidStrand (π x)) (returnStrand x) (A * relabel P u) (A * relabel P v) := by
        have := (h.relabel P).mul_left A
        rwa [hPb, hPw] at this
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem x ((h₁.mul_right hB') k))
    exact funext fun w => propext ⟨fun e => h'.symm.trans e, fun e => h'.trans e⟩

end StabilisedSeries

/-- The loop through three strands that runs down, up and down again. -/
def zigzagLoop : StrandLoop 3 where
  strands := [0, 1, 2]
  nodup := by decide
  mem := by decide
  isUp k := decide (k = 1)

/-- The strands of a closed braid as strands of the closed braid with one place more. -/
def addPlace : Fin (n + n) ↪ Fin (n + 1 + (n + 1)) where
  toFun := Fin.addCases (fun k => braidStrand k.castSucc) fun k => returnStrand k.castSucc
  inj' := by
    intro s t
    refine Fin.addCases (fun a => ?_) (fun a => ?_) s <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) t <;>
      simp only [Fin.addCases_left, Fin.addCases_right] <;> intro e
    · rw [Fin.castSucc_injective _ (Fin.castAdd_injective _ _ e)]
    · exact absurd e (braidStrand_ne_returnStrand _ _)
    · exact absurd e.symm (braidStrand_ne_returnStrand _ _)
    · rw [Fin.castSucc_injective _ (Fin.natAdd_injective _ _ e)]

/-- The assignment that leaves the strands of a new last place bare. -/
def oldPlaces : Fin (n + 1 + (n + 1)) → Option (Fin (n + n)) :=
  Fin.addCases (fun k => (firstStrands n k).map braidStrand)
    fun k => (firstStrands n k).map returnStrand

/-- The new place is bare, the others are themselves. -/
theorem firstStrands_eq_some {k : Fin (n + 1)} {a : Fin n} :
    firstStrands n k = some a ↔ k = a.castSucc := by
  simp only [firstStrands]
  split_ifs with h <;> simp [Fin.ext_iff]
  omega

/-- A braid strand with a place more. -/
theorem addPlace_braidStrand (k : Fin n) :
    addPlace (braidStrand k) = braidStrand k.castSucc := by
  change Fin.addCases (motive := fun _ => Fin (n + 1 + (n + 1)))
    (fun a => braidStrand a.castSucc) (fun a => returnStrand a.castSucc) (Fin.castAdd n k) = _
  rw [Fin.addCases_left]

/-- A return strand with a place more. -/
theorem addPlace_returnStrand (k : Fin n) :
    addPlace (returnStrand k) = returnStrand k.castSucc := by
  change Fin.addCases (motive := fun _ => Fin (n + 1 + (n + 1)))
    (fun a => braidStrand a.castSucc) (fun a => returnStrand a.castSucc) (Fin.natAdd n k) = _
  rw [Fin.addCases_right]

/-- Leaving the new place bare inverts adding it. -/
theorem oldPlaces_eq_some (s : Fin (n + 1 + (n + 1))) (t : Fin (n + n)) :
    oldPlaces s = some t ↔ s = addPlace t := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) s <;>
    refine Fin.addCases (fun a => ?_) (fun a => ?_) t <;>
    simp only [oldPlaces, addPlace_braidStrand, addPlace_returnStrand, Fin.addCases_left,
      Fin.addCases_right, Option.map_eq_some_iff]
  · exact ⟨fun ⟨b, hb, e⟩ => by rw [firstStrands_eq_some.1 hb, Fin.castAdd_injective _ _ e],
      fun e => ⟨a, firstStrands_eq_some.2 (Fin.castAdd_injective _ _ e), rfl⟩⟩
  · exact ⟨fun ⟨b, _, e⟩ => absurd e (braidStrand_ne_returnStrand _ _),
      fun e => absurd e (braidStrand_ne_returnStrand _ _)⟩
  · exact ⟨fun ⟨b, _, e⟩ => absurd e.symm (braidStrand_ne_returnStrand _ _),
      fun e => absurd e.symm (braidStrand_ne_returnStrand _ _)⟩
  · exact ⟨fun ⟨b, hb, e⟩ => by rw [firstStrands_eq_some.1 hb, Fin.natAdd_injective _ _ e],
      fun e => ⟨a, firstStrands_eq_some.2 (Fin.natAdd_injective _ _ e), rfl⟩⟩

/-- The regroupings of the first places are those of the braid without the last place. -/
theorem strandMapSeries_topSeries (Φ : FreeSeries R (Fin 2)) :
    strandMapSeries oldPlaces (topSeries (n := n) Φ) = topPrefix (n := n + 1) Φ n := by
  rw [topPrefix, topSeries, map_list_prod, List.map_map]
  have ht : (List.finRange (n + 1)).take n = (List.finRange n).map Fin.castSucc :=
    List.ext_getElem (by simp) fun k h₁ h₂ => by simp
  rw [ht, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
  simp only [Function.comp_apply, capAssoc, strandMapSeries_assoc]
  congr 1 <;> ext s <;>
    simp only [mem_preimage, oldPlaces_eq_some, Finset.mem_singleton, exists_eq_left,
      mem_braidBlock]
  · constructor
    · rintro ⟨t, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a.castSucc, by simpa using ha, by simp [addPlace_braidStrand]⟩
    · rintro ⟨a, ha, rfl⟩
      rw [Finset.mem_Iio, Fin.lt_def] at ha
      simp only [Fin.val_castSucc] at ha
      exact ⟨braidStrand ⟨a, by omega⟩, ⟨_, Finset.mem_Iio.2 ha, rfl⟩,
        by rw [addPlace_braidStrand]; rfl⟩
  · simp [addPlace_braidStrand]
  · simp [addPlace_returnStrand, -Fin.natAdd_eq_addNat]

/-- A renumbering that agrees on the old places commutes with leaving the new one bare. -/
theorem relabel_strandMapSeries_oldPlaces {τ : Equiv.Perm (Fin (n + n))}
    {σ : Equiv.Perm (Fin (n + 1 + (n + 1)))}
    (h : ∀ d, oldPlaces (σ d) = (oldPlaces d).map τ) (z : gradedCompletion (degree R (n + n))) :
    relabel σ (strandMapSeries oldPlaces z) = strandMapSeries oldPlaces (relabel τ z) := by
  simp only [relabel, strandMapSeries_strandMapSeries]
  congr 2
  funext c
  have := h (σ.symm c)
  rw [Equiv.apply_symm_apply] at this
  simp [this, Option.bind_map]

/-- Putting a new last place into the orbit of one place keeps one orbit and cannot join two. -/
theorem sameCycle_iff_of_lastPlace {π : Equiv.Perm (Fin (n + 1))} {τ : Equiv.Perm (Fin n)}
    {y : Fin n} (hcast : ∀ a : Fin n, π a.castSucc = if a = y then Fin.last n else (τ a).castSucc)
    (hlast : π (Fin.last n) = (τ y).castSucc) :
    (∀ i j, π.SameCycle i j) ↔ ∀ i j, τ.SameCycle i j := by
  constructor
  · intro h
    let φ : Fin (n + 1) → Fin n := Fin.lastCases y id
    have hstep : ∀ s, τ.SameCycle (φ s) (φ (π s)) := by
      intro s
      induction s using Fin.lastCases with
      | last => simp [φ, hlast, Equiv.Perm.sameCycle_apply_right, Equiv.Perm.SameCycle.refl]
      | cast a =>
        rw [hcast]
        split_ifs with ha
        · simp [φ, ha, Equiv.Perm.SameCycle.refl]
        · simp [φ, Equiv.Perm.sameCycle_apply_right, Equiv.Perm.SameCycle.refl]
    intro i j
    obtain ⟨k, hk⟩ := (h i.castSucc j.castSucc).exists_nat_pow_eq
    suffices τ.SameCycle (φ i.castSucc) (φ ((π ^ k) i.castSucc)) by simpa [φ, hk] using this
    clear hk
    induction k with
    | zero => simp [Equiv.Perm.SameCycle.refl]
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans (hstep _)
  · intro h
    have hstep : ∀ a, π.SameCycle a.castSucc (τ a).castSucc := fun a => by
      by_cases ha : a = y
      · subst ha
        exact ⟨2, by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two,
          Equiv.Perm.mul_apply, hcast, if_pos rfl, hlast]⟩
      · exact ⟨1, by rw [zpow_one, hcast, if_neg ha]⟩
    have hy : π.SameCycle y.castSucc (Fin.last n) :=
      ⟨1, by rw [zpow_one, hcast, if_pos rfl]⟩
    have key : ∀ s, π.SameCycle y.castSucc s := by
      intro s
      induction s using Fin.lastCases with
      | last => exact hy
      | cast a =>
        obtain ⟨k, rfl⟩ := (h y a).exists_nat_pow_eq
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans (hstep _)
    exact fun i j => (key i).symm.trans (key j)

/-- Without the new place, the loop of a stabilised braid is that of the braid. -/
theorem filter_strands_ofClosure {π : Equiv.Perm (Fin (n + 1))} {τ : Equiv.Perm (Fin n)}
    {y : Fin n} (hπ : ∀ i j, π.SameCycle i j) (hτ : ∀ i j, τ.SameCycle i j)
    (hcast : ∀ a : Fin n, π a.castSucc = if a = y then Fin.last n else (τ a).castSucc)
    (hlast : π (Fin.last n) = (τ y).castSucc) :
    (ofClosure π hπ (π (Fin.last n))).strands.filter (fun s => decide (∃ t, addPlace t = s)) =
      (ofClosure τ hτ (τ y)).strands.map addPlace := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := y.isLt; omega⟩
  set u := visit τ (τ y) with hu
  set V := visit π (π (Fin.last (m + 1))) with hV
  have hstep : ∀ i, u (i + 1) = τ⁻¹ (u i) := fun i => by simp [u, visit, pow_succ']
  have hStep : ∀ i, V (i + 1) = π⁻¹ (V i) := fun i => by simp [V, visit, pow_succ']
  have hV1 : V 1 = Fin.last (m + 1) := by simp [V, visit]
  have hinv : ∀ a, a ≠ τ y → π⁻¹ a.castSucc = (τ⁻¹ a).castSucc := fun a ha => by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hcast, if_neg, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply]
    intro e
    exact ha (by rw [← e]; simp)
  have hVk : ∀ i, i ≤ m → V (i + 2) = (u (i + 1)).castSucc := by
    intro i hi
    induction i with
    | zero =>
      have hu1 : u 1 = y := by simp [u, visit]
      rw [hStep, hV1, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hu1, hcast, if_pos rfl]
    | succ i ih =>
      rw [hStep, ih (by omega), hstep (i + 1), hinv]
      intro e
      have h0 : u 0 = τ y := by simp [u, visit]
      have := (visit_bijective hτ (τ y)).1 (a₁ := ⟨i + 1, by omega⟩) (a₂ := ⟨0, by omega⟩)
        (e.trans h0.symm)
      simp at this
  have h0 : V 0 = (u 0).castSucc := by simpa [V, u, visit] using hlast
  have hb : ∀ a : Fin (m + 1), decide (∃ t, addPlace t = braidStrand a.castSucc) = true :=
    fun a => decide_eq_true ⟨_, addPlace_braidStrand a⟩
  have hr : ∀ a : Fin (m + 1), decide (∃ t, addPlace t = returnStrand a.castSucc) = true :=
    fun a => decide_eq_true ⟨_, addPlace_returnStrand a⟩
  have hbl : decide (∃ t, addPlace t = braidStrand (Fin.last (m + 1))) = false :=
    decide_eq_false fun ⟨t, ht⟩ => by
      revert ht
      refine Fin.addCases (fun a e => ?_) (fun a e => ?_) t
      · rw [addPlace_braidStrand] at e
        exact Fin.castSucc_ne_last a (Fin.castAdd_injective _ _ e)
      · rw [addPlace_returnStrand] at e
        exact braidStrand_ne_returnStrand _ _ e.symm
  have hrl : decide (∃ t, addPlace t = returnStrand (Fin.last (m + 1))) = false :=
    decide_eq_false fun ⟨t, ht⟩ => by
      revert ht
      refine Fin.addCases (fun a e => ?_) (fun a e => ?_) t
      · rw [addPlace_braidStrand] at e
        exact braidStrand_ne_returnStrand _ _ e
      · rw [addPlace_returnStrand] at e
        exact Fin.castSucc_ne_last a (Fin.natAdd_injective _ _ e)
  rw [strands_ofClosure, strands_ofClosure, List.range_succ_eq_map, List.range_succ_eq_map,
    ← hu, ← hV]
  simp only [List.flatMap_cons, List.map_cons, List.flatMap_map, List.filter_append,
    List.map_append, List.map_flatMap, List.filter_flatMap, Nat.succ_eq_add_one, Nat.zero_add,
    h0, hV1, hVk 0 (by omega)]
  simp only [List.filter_cons, List.filter_nil, hb, hr, hbl, hrl, addPlace_braidStrand,
    addPlace_returnStrand, List.map_nil, if_true, Bool.false_eq_true, if_false, List.nil_append,
    List.cons_append]
  refine congrArg (_ :: _ :: ·) (List.flatMap_congr fun i hi => ?_)
  rw [List.mem_range] at hi
  simp only [show i + 1 + 1 = i + 2 from rfl, show i + 2 + 1 = i + 1 + 2 from rfl,
    hVk i (by omega), hVk (i + 1) (by omega), hb, hr, if_true]

/-- The associator on three strands met one after another, down, up and down, has the value of
the zigzag. -/
theorem map_assoc_zigzag {L : StrandLoop m} (g : HorizontalChordAlgebra R m →ₗ[R]
      UnframedCircleSum R) (hg : ∀ w, g (chordWordProd R w) = L.wordValue w)
    (g₃ : HorizontalChordAlgebra R 3 →ₗ[R] UnframedCircleSum R)
    (hg₃ : ∀ w, g₃ (chordWordProd R w) = zigzagLoop.wordValue w)
    {b w c : Fin m} {rest : List (Fin m)} (hrot : L.strands ~r b :: w :: c :: rest)
    (hb : L.isUp b = false) (hw : L.isUp w = true) (hc : L.isUp c = false)
    (Φ : FreeSeries R (Fin 2)) (k : ℕ) :
    g (component k (assoc {b} {w} {c} Φ)) = g₃ (component k (onThreeStrands Φ)) := by
  have hnd : (b :: w :: c :: rest).Nodup := hrot.perm.nodup_iff.1 L.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hbw, hbc, hbr⟩, ⟨hwc, hwr⟩, hcr, -⟩ := hnd
  let e : Fin 3 ↪ Fin m := ⟨![b, w, c], List.nodup_ofFn.1 (by
    simp [List.ofFn_succ, hbw, hbc, hwc])⟩
  rw [assoc, component_strandMapSeries']
  refine map_strandMap_embedding zigzagLoop L g₃ g hg₃ hg e _ (fun a i => ?_) ?_ ?_ _
  · simp only [blockMap, Finset.mem_singleton]
    split_ifs with h₁ h₂ h₃
    · exact ⟨fun h => by cases h; exact h₁, fun h => congrArg some (e.injective (h₁.symm.trans h))⟩
    · exact ⟨fun h => by cases h; exact h₂, fun h => congrArg some (e.injective (h₂.symm.trans h))⟩
    · exact ⟨fun h => by cases h; exact h₃, fun h => congrArg some (e.injective (h₃.symm.trans h))⟩
    · refine ⟨nofun, fun h => ?_⟩
      subst h
      fin_cases i
      · exact absurd rfl h₁
      · exact absurd rfl h₂
      · exact absurd rfl h₃
  · refine (ChordWord.isRotated_filter _ hrot).trans ⟨0, ?_⟩
    have hnone : rest.filter (fun s => decide (∃ i, e i = s)) = [] := by
      refine List.filter_eq_nil_iff.2 fun s hs => ?_
      simp only [decide_eq_true_eq, not_exists]
      intro i hi
      fin_cases i <;> simp [e] at hi <;> subst hi <;> contradiction
    rw [List.rotate_zero, show b :: w :: c :: rest = e 0 :: e 1 :: e 2 :: rest from rfl,
      List.filter_cons_of_pos (by simp), List.filter_cons_of_pos (by simp),
      List.filter_cons_of_pos (by simp), hnone]
    rfl
  · intro i
    fin_cases i <;> simp [e, zigzagLoop, hb, hc, hw]

/-- A stabilisation sends the neighbour of the new place to it, the new place to where the
neighbour went, and the others where they went. -/
theorem toPerm_stabilization (hn : 0 < n) (f : BraidGroup n) (positive : Bool) :
    (∀ a : Fin n, toPerm (stabilization hn f positive) a.castSucc =
      if a = ⟨n - 1, by omega⟩ then Fin.last n else (toPerm f a).castSucc) ∧
      toPerm (stabilization hn f positive) (Fin.last n) =
        (toPerm f ⟨n - 1, by omega⟩).castSucc := by
  set π := toPerm (stabilization hn f positive)
  set τ := toPerm f
  let y : Fin n := ⟨n - 1, by omega⟩
  set x := Fin.last n
  have hπval : ∀ a : Fin (n + 1),
      π a = toPerm (inclusion n.le_succ f) (Equiv.swap y.castSucc x a) := fun a => by
    have e1 : left (⟨n - 1, by omega⟩ : Fin (n + 1 - 1)) = y.castSucc := rfl
    have e2 : right (⟨n - 1, by omega⟩ : Fin (n + 1 - 1)) = x := by
      ext; simp [right, x]; omega
    cases positive <;>
      simp [π, stabilization, Equiv.Perm.mul_apply, e1, e2]
  refine ⟨fun a => ?_, ?_⟩
  · rw [hπval]
    split_ifs with ha
    · subst ha
      rw [Equiv.swap_apply_left, toPerm_inclusion_last]
    · rw [Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective n).ne (show a ≠ y from ha))
        (Fin.castSucc_ne_last a),
        toPerm_inclusion_castSucc]
  · rw [hπval, Equiv.swap_apply_right, toPerm_inclusion_castSucc]

variable [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)} (hΦ : IsDrinfeldSeries Φ)
include hΦ

omit hΦ in
/-- The bottom of the closed series of a stabilised braid, with the two strands of the new kink
exchanged, is that of the braid. -/
theorem swap_relabel_bottom (hΦ : IsDrinfeldSeries Φ) {π : Equiv.Perm (Fin (n + 1))}
    {τ : Equiv.Perm (Fin n)} {y : Fin n}
    (hπcast : ∀ a : Fin n, π a.castSucc = if a = y then Fin.last n else (τ a).castSucc)
    (hπx : π (Fin.last n) = (τ y).castSucc) :
    strandMapSeries (some ∘ Equiv.swap (braidStrand (π (Fin.last n))) (braidStrand (Fin.last n)))
        (relabel (besidePerm π) (antipodeSeries (topPrefix Φ n))) =
      strandMapSeries oldPlaces (relabel (besidePerm τ) (bottomSeries Φ)) := by
  rw [show (some ∘ Equiv.swap (braidStrand (π (Fin.last n))) (braidStrand (Fin.last n))) =
      fun c => some
      ((Equiv.swap (braidStrand (π (Fin.last n))) (braidStrand (Fin.last n))).symm c) from by
        rw [Equiv.symm_swap]; rfl]
  rw [← relabel, relabel_relabel, ← strandMapSeries_topSeries, antipodeSeries_strandMapSeries,
    antipodeSeries_topSeries hΦ]
  have hfs : ∀ a : Fin n, firstStrands n a.castSucc = some a := fun a =>
    firstStrands_eq_some.2 rfl
  refine relabel_strandMapSeries_oldPlaces (fun d => ?_) _
  refine Fin.addCases (fun a => ?_) (fun a => ?_) d
  · induction a using Fin.lastCases with
    | last =>
      simp [Equiv.Perm.mul_apply, oldPlaces, firstStrands]
    | cast a =>
      rw [Equiv.Perm.mul_apply, besidePerm_braidStrand, hπcast, hπx]
      split_ifs with ha
      · subst ha
        simp [Equiv.swap_apply_right, oldPlaces, hfs]
      · rw [Equiv.swap_apply_of_ne_of_ne]
        · simp [oldPlaces, hfs]
        · simp [ha]
        · simp [Fin.ext_iff]
          omega
  · rw [Equiv.Perm.mul_apply, besidePerm_returnStrand, Equiv.swap_apply_of_ne_of_ne
      (braidStrand_ne_returnStrand _ _).symm (braidStrand_ne_returnStrand _ _).symm]
    cases h : firstStrands n a <;>
      simp [oldPlaces, h, besidePerm_returnStrand, -Fin.natAdd_eq_addNat]

/-- A braid on one strand more whose new strand is straight has the series of the braid on the old
places. -/
theorem beside_braidSeries_inclusion (f : BraidGroup n) :
    beside (braidSeries hΦ (inclusion n.le_succ f)) =
      strandMapSeries oldPlaces (beside (braidSeries hΦ f)) := by
  simp only [beside, braidSeries_inclusion, strandMapSeries_strandMapSeries]
  congr 2
  funext s
  refine Fin.addCases (fun a => ?_) (fun a => ?_) s
  · simp only [besideMap, oldPlaces, Fin.addCases_left, Option.bind_some]
    cases h : firstStrands n a <;> simp [besideMap]
  · simp only [besideMap, oldPlaces, Fin.addCases_right, Option.bind_none]
    cases h : firstStrands n a <;> simp [besideMap, -Fin.natAdd_eq_addNat]

/-- Gluing the closed series of a stabilised braid along its loop gives that of the braid times
the value of the zigzag. -/
theorem glue_stabilization (hn : 0 < n) (f : BraidGroup n) (positive : Bool)
    (hπ : ∀ i j, (toPerm (stabilization hn f positive)).SameCycle i j) (j : Fin (n + 1))
    (hτ : ∀ i j, (toPerm f).SameCycle i j) (j' : Fin n)
    (k : ℕ) :
    (ofClosure (toPerm (stabilization hn f positive)) hπ j).glue (component k
        (topSeries Φ * beside (braidSeries hΦ (stabilization hn f positive)) *
          relabel (besidePerm (toPerm (stabilization hn f positive))) (bottomSeries Φ))) =
      ∑ p ∈ Finset.antidiagonal k,
        (ofClosure (toPerm f) hτ j').glue (component p.1 (topSeries Φ *
          beside (braidSeries hΦ f) * relabel (besidePerm (toPerm f)) (bottomSeries Φ))) *
        zigzagLoop.glue (component p.2 (onThreeStrands Φ)) := by
  set π := toPerm (stabilization hn f positive) with hπdef
  set τ := toPerm f with hτdef
  let y : Fin n := ⟨n - 1, by omega⟩
  set x := Fin.last n with hx
  have hπcast : ∀ a : Fin n, π a.castSucc = if a = y then x else (τ a).castSucc :=
    (toPerm_stabilization hn f positive).1
  have hπx : π x = (τ y).castSucc := (toPerm_stabilization hn f positive).2
  -- modulo caps and cups
  have hmid := glue_eq_zero_of_mem_side hπ j (sideEq_stabilization hΦ hn f positive k)
  rw [map_sub, sub_eq_zero] at hmid
  rw [hmid]
  -- the loop from the kink
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hV1 : visit π (π x) 1 = x := by simp [visit]
  set L := ofClosure π hπ j with hL
  set L' := ofClosure τ hτ j' with hL'
  have hstrands : L.strands ~r (ofClosure π hπ (π x)).strands :=
    ofClosure_isRotated hπ (π x) j
  obtain ⟨rest, hrest⟩ : ∃ rest, (ofClosure π hπ (π x)).strands =
      braidStrand (π x) :: returnStrand x :: braidStrand x :: rest := by
    rw [strands_ofClosure, List.range_succ_eq_map, List.range_succ_eq_map]
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    exact ⟨_, by
      rw [show visit π (π x) 0 = π x from rfl, show visit π (π x) (0 + 1) = x from hV1]⟩
  have hrot := hrest ▸ hstrands
  have hb : L.isUp (braidStrand (π x)) = false := by simp [L, ofClosure]
  have hc : L.isUp (braidStrand x) = false := by simp [L, ofClosure]
  have hw : L.isUp (returnStrand x) = true := by
    simp [L, ofClosure, -Fin.natAdd_eq_addNat]
  -- the three series
  set X : Finset (Fin (m + 1 + 1 + (m + 1 + 1))) :=
    braidBlock (Finset.Iio x) ∪ returnBlock (Finset.Iio x) with hX
  have hxmem : topPrefix Φ (m + 1) * beside (braidSeries hΦ (inclusion (m + 1).le_succ f)) ∈
      seriesInside (R := R) X := by
    refine mul_mem (seriesInside_mono (fun s hs => ?_) (topPrefix_mem (m + 1))) ?_
    · simp only [Finset.mem_union, mem_braidBlock, mem_returnBlock, Finset.mem_filter,
        Finset.mem_univ, true_and, X, Finset.mem_Iio, hx, Fin.lt_def, Fin.val_last] at hs ⊢
      exact hs
    · simp only [beside, braidSeries_inclusion, strandMapSeries_strandMapSeries]
      refine strandMapSeries_mem_seriesInside _ (fun t => ?_) _
      refine Fin.addCases (fun a ha => ?_) (fun a ha => ?_) t
      · simp only [besideMap, firstStrands, Fin.addCases_left, Option.bind_some] at ha
        refine Finset.mem_union_left _ ?_
        rw [braidStrand_mem_braidBlock, Finset.mem_Iio, Fin.lt_def, hx, Fin.val_last]
        by_contra h
        exact ha (dif_neg h)
      · exact absurd (by simp [besideMap, -Fin.natAdd_eq_addNat]) ha
  rw [L.component_mul_mul_of_inside L.glue L.glue_prod hrot hb hc (X := X)
    (Y := avoiding (braidStrand (π x)) (returnStrand x))
    (by simp [X, -Fin.natAdd_eq_addNat]) (by simp [mem_avoiding, -Fin.natAdd_eq_addNat]) hxmem
    (assoc_mem_seriesInside (by simp [π, x]) (by simp [x, -Fin.natAdd_eq_addNat])
      (by simp [x]))
    (relabel_antipode_topPrefix_mem_avoiding π (by simp [hx]))]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [swap_relabel_bottom hΦ hπcast hπx, ← strandMapSeries_topSeries,
      beside_braidSeries_inclusion hΦ f, ← map_mul, ← map_mul, component_strandMapSeries']
    refine map_strandMap_embedding L' L L'.glue L.glue L'.glue_prod L.glue_prod addPlace
      oldPlaces oldPlaces_eq_some ?_
      (Fin.addCases (fun a => by simp [L, L', addPlace_braidStrand, ofClosure])
        (fun a => by simp [L, L', addPlace_returnStrand, ofClosure, -Fin.natAdd_eq_addNat])) _
    refine (ChordWord.isRotated_filter _ hstrands).trans ?_
    rw [filter_strands_ofClosure hπ hτ hπcast hπx]
    exact (ofClosure_isRotated hτ j' (τ y)).map addPlace
  · exact map_assoc_zigzag L.glue L.glue_prod zigzagLoop.glue zigzagLoop.glue_prod hrot hb hw
      hc Φ _

omit hΦ in
/-- The value of the zigzag that a stabilisation puts into a closed braid. -/
def kinkSeries (Φ : FreeSeries R (Fin 2)) : UnframedCircleSeries R :=
  zigzagLoop.glueSeries (onThreeStrands Φ)

omit [Algebra ℚ R] hΦ in
/-- A loop without chords is the circle without chords. -/
theorem glue_one (L : StrandLoop m) : L.glue (R := R) 1 = 1 := by
  have h : L.glue (R := R) 1 = L.wordValue [] := L.glue_prod []
  rw [h, wordValue, labelledValue, if_pos (by simp [label])]
  have hw : L.wordSign ((label ([] : List (Fin m × Fin m))).map Prod.snd) = 1 := by
    simp [label, wordSign]
  rw [hw, one_smul]
  show DirectSum.lof R ℕ (fun k => ChordSpace R Skeleton.circle k) 0 (ChordSpace.ofFramed R _) =
    DirectSum.lof R ℕ (fun k => ChordSpace R Skeleton.circle k) 0 ChordSpace.circleOne
  rw [ChordSpace.circleOne, FramedChordSpace.circleOne, FramedChordSpace.one,
    FramedChordSpace.closeUpEquiv_ofDiagram, ChordDiagram.empty, ChordDiagram.closeUp_mk,
    ← ChordWord.classOf_word_fin]
  refine congrArg _ (congrArg _ (ChordWord.classOf_congr (Equiv.refl _) fun c => .of_eq ?_))
  exact Subsingleton.elim _ _

/-- The kink series has constant term one. -/
theorem component_zero_kinkSeries : component 0 (kinkSeries Φ) = 1 := by
  rw [kinkSeries, component_glueSeries, component_onThreeStrands, hΦ.isGroupLike.1, map_one,
    glue_one]

/-- The kink series is invertible. -/
theorem isUnit_kinkSeries : IsUnit (kinkSeries Φ) :=
  isUnit_of_component_zero_eq_one (component_zero_kinkSeries hΦ)

/-- Stabilising multiplies the series of a closed braid by the value of the zigzag, for either
sign. -/
theorem closureSeries_stabilization (hn : 0 < n) (f : BraidGroup n) (positive : Bool) :
    closureSeries hΦ (stabilization hn f positive) = closureSeries hΦ f * kinkSeries Φ := by
  obtain ⟨h₁, h₂⟩ := toPerm_stabilization hn f positive
  have hiff := sameCycle_iff_of_lastPlace h₁ h₂
  by_cases h : ∀ i j, (toPerm f).SameCycle i j
  · rw [closureSeries, closureSeries, closingSeries_eq (hiff.2 h) ⟨0, n.succ_pos⟩,
      closingSeries_eq h ⟨0, hn⟩]
    refine GradedCompletion.ext fun k => ?_
    rw [component_glueSeries, glue_stabilization hΦ hn f positive _ _ h ⟨0, hn⟩, component_mul]
    simp only [kinkSeries, component_glueSeries]
  · rw [closureSeries, closureSeries, closingSeries, closingSeries,
      dif_neg fun e => h (hiff.1 e.2), dif_neg fun e => h e.2, zero_mul]

end Canon.FiniteType.StrandBlocks

end
