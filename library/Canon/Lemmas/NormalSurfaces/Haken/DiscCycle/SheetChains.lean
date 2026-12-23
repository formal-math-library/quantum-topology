/-
The chains of the segments with one value.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TetrahedronHandshake
import Mathlib.Data.Set.Finite.Lattice

/-!
# Chains of the segments of one value

Let the segments of a lifted regluing have equivariant values.  Over each segment below one
segment has the value one, and where it ends the value changes.  In each tetrahedron the ends of
this value are the ends of a chain along the kept ends, as there are evenly many on every curve.
These chains close up the changes of the value across the faces.  Moved into the first copy, they
close up the changes of the kept layer inside the tetrahedra.

## Main definitions

* `NormalSurfaces.Haken.Naming.Regluing.valueChain`, `visitChain`: the changes of the segments
  of value one across the faces, and of the kept layer in the tetrahedra of the first copy.
* `NormalSurfaces.Haken.Naming.Regluing.markedEnds`: the ends with value one.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.exists_endChain`: the chain of one tetrahedron.
* `NormalSurfaces.Haken.Naming.Regluing.chainEnds_valueChain_add`, `chainEnds_visitChain_add`:
  both sums close up.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  {N : Naming g hx} (hκ : ∀ f, κ f * κ (g.partner f) = 1)

/-- A chain moved by a translation. -/
theorem IsTraceChain.translate {J : Set (CellFlag (liftCoordinates G x) × ℕ)}
    {c : Fin 3 → CellFlag (liftCoordinates G x) × ℕ → ZMod 2}
    (h : (N.lift hκ).IsTraceChain J c) (k : G)
    (hJ : ∀ p, translateRegion k p ∈ J → p ∈ J) :
    (N.lift hκ).IsTraceChain J fun j p => c j (translateRegion k p) where
  finite := (h.finite.preimage
    (Function.injective_id.prodMap (translateRegion_injective k)).injOn :)
  support j p hp :=
    ⟨(crossesKind_translate hκ k j p).1 (h.support j _ hp).1, hJ p (h.support j _ hp).2⟩
  flip j p hp := by
    rw [← kindFlip_translate hκ k j p]
    exact h.flip j _ ((crossesKind_translate hκ k j p).2 hp)

/-- The count of a chain moved by a translation. -/
theorem sideCount_translate (c : Fin 3 → CellFlag (liftCoordinates G x) × ℕ → ZMod 2) (k : G)
    (j : Fin 3) (y : CellFlag (liftCoordinates G x)) :
    (N.lift hκ).sideCount (fun i p => c i (translateRegion k p)) j y =
      (N.lift hκ).sideCount c j (Haken.translate k y) := by
  unfold sideCount
  rw [N.total_lift hκ, N.total_lift hκ, flagBelow_translate]
  rfl

namespace Regluing

variable {u : τ → Fin 4 → ZMod 2} {R : N.Regluing u}
  {c : Bool × CellFlag (liftCoordinates G x) × ℕ → G}

/-- The curves where the kept layer ends. -/
def keptEnds (R : N.Regluing u) : Set (CellFlag x × ℕ) :=
  {p | N.IsTrace p.1 p.2 ∧ jumpsIn (R.mem false) p}

/-- The curves where the kept layer ends are whole. -/
theorem keptEnds_closed (p q : CellFlag x × ℕ) (h : N.TraceStep p q) (hp : p ∈ R.keptEnds) :
    q ∈ R.keptEnds :=
  ⟨h.isTrace.2, (R.jumpsIn_congr (Relation.EqvGen.rel p q h) false).1 hp.2⟩

open scoped Classical in
/-- The ends of the kept layer across the faces where the value is one. -/
def markedEnds (R : N.Regluing u) (c : Bool × CellFlag (liftCoordinates G x) × ℕ → G) :
    Set (CellFlag (liftCoordinates G x) × ℕ) :=
  {p | (N.lift hκ).CrossesKind 2 p ∧ jumpsIn ((R.lift hκ).mem false) p ∧
    c (false, traceSide p (presentSide ((R.lift hκ).mem false) p)) = 1}

open scoped Classical in
/-- The changes across the faces of the kept segments of value one. -/
noncomputable def valueChain (R : N.Regluing u)
    (c : Bool × CellFlag (liftCoordinates G x) × ℕ → G) (j : Fin 3)
    (p : CellFlag (liftCoordinates G x) × ℕ) : ZMod 2 :=
  if j = 2 ∧ (N.lift hκ).CrossesKind 2 p then
    (R.lift hκ).markValue c false 1 p + (R.lift hκ).markValue c false 1 (p.1, p.2 + 1)
  else 0

open scoped Classical in
/-- The changes of the kept layer in the tetrahedra of the first copy. -/
noncomputable def visitChain (R : N.Regluing u) (j : Fin 3)
    (p : CellFlag (liftCoordinates G x) × ℕ) : ZMod 2 :=
  if p.1.tetrahedron.2 = 1 ∧ j ≠ 2 ∧ (N.lift hκ).CrossesKind j p then
    (if (R.lift hκ).mem false p = true then 1 else 0) +
      if (R.lift hκ).mem false (p.1, p.2 + 1) = true then 1 else 0
  else 0

/-- A translated end. -/
theorem value_translateRegion
    (heq : ∀ k ℓ p, c (ℓ, translateRegion k p) = k * c (ℓ, p)) (k : G)
    (p : CellFlag (liftCoordinates G x) × ℕ) :
    c (false, traceSide (translateRegion k p)
        (presentSide ((R.lift hκ).mem false) (translateRegion k p))) =
      k * c (false, traceSide p (presentSide ((R.lift hκ).mem false) p)) :=
  heq k false (traceSide p (presentSide ((R.lift hκ).mem false) p))

/-- A change of the kept layer. -/
theorem kept_change (p : CellFlag (liftCoordinates G x) × ℕ)
    [Decidable (jumpsIn ((R.lift hκ).mem false) p)] :
    ((if (R.lift hκ).mem false p = true then 1 else 0) +
      if (R.lift hκ).mem false (p.1, p.2 + 1) = true then 1 else 0 : ZMod 2) =
      if jumpsIn ((R.lift hκ).mem false) p then 1 else 0 := by
  unfold jumpsIn
  by_cases h₁ : (R.lift hκ).mem false p = true <;>
    by_cases h₂ : (R.lift hκ).mem false (p.1, p.2 + 1) = true <;>
      simp [h₁, h₂, CharTwo.add_self_eq_zero]

variable (hc : (R.lift hκ).IsSegmentValue c)
include hc

open scoped Classical in
/-- Across the faces the changes are the marked ends. -/
theorem valueChain_eq (j : Fin 3) (p : CellFlag (liftCoordinates G x) × ℕ) :
    R.valueChain hκ c j p = if j = 2 ∧ p ∈ R.markedEnds hκ c then 1 else 0 := by
  unfold valueChain
  by_cases hj : j = 2 ∧ (N.lift hκ).CrossesKind 2 p
  · have h := hc.markValue_change false 1 hj.2 (fun _ => 1) fun _ _ => rfl
    simp only [one_mul] at h
    rw [if_pos hj, h, endMark]
    by_cases hjump : jumpsIn ((R.lift hκ).mem false) p
    · rw [if_pos hjump]
      exact if_congr ⟨fun e => ⟨hj.1, hj.2, hjump, e⟩, fun e => e.2.2.2⟩ rfl rfl
    · rw [if_neg hjump, if_neg fun e => hjump e.2.2.1]
  · rw [if_neg hj, if_neg fun e => hj ⟨e.1, e.2.1⟩]

omit hc in
/-- The kept layer's changes in the first copy are a chain. -/
theorem isTraceChain_visitChain [Finite τ] :
    (N.lift hκ).IsTraceChain (R.lift hκ).keptEnds (R.visitChain hκ) where
  finite := by
    classical
    have hT : {ψ : CellFlag (liftCoordinates G x) | ψ.tetrahedron.2 = 1}.Finite :=
      (Set.finite_range fun φ : CellFlag x => liftFlag φ (1 : G)).subset fun ψ hψ =>
        ⟨flagBelow ψ, (eq_of_flagBelow rfl hψ.symm)⟩
    refine ((Set.finite_univ (α := Fin 3)).prod
      (finite_regions (N := N.lift hκ) hT)).subset fun i hi => ?_
    unfold visitChain at hi
    simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_forall] at hi
    obtain ⟨⟨h₁, -, h₂⟩, -⟩ := hi
    exact ⟨Set.mem_univ _, h₁, h₂.isTrace.isRegion.1⟩
  support j p hp := by
    classical
    unfold visitChain at hp
    by_cases h : p.1.tetrahedron.2 = 1 ∧ j ≠ 2 ∧ (N.lift hκ).CrossesKind j p
    · refine ⟨h.2.2, h.2.2.isTrace, ?_⟩
      by_contra hnj
      rw [if_pos h, kept_change hκ, if_neg hnj] at hp
      exact hp rfl
    · rw [if_neg h] at hp
      exact absurd rfl hp
  flip j p hp := by
    classical
    have hs : (N.lift hκ).traceSetoid p ((N.lift hκ).kindFlip j p) :=
      Relation.EqvGen.rel _ _ (traceStep_kindFlip hp)
    unfold visitChain
    rw [kept_change hκ, kept_change hκ]
    by_cases hj : j = 2
    · simp [hj]
    have ht : ((N.lift hκ).kindFlip j p).1.tetrahedron = p.1.tetrahedron := by
      obtain rfl | rfl := (by decide : ∀ j : Fin 3, j ≠ 2 → j = 0 ∨ j = 1) j hj
      · rw [(kindFlip_apply _).1]
        rfl
      · rw [(kindFlip_apply _).2.1]
        exact tetrahedron_flagAt p.1.edge _ _ _ p.1.index p.1.index_lt_edgeCount
    refine if_congr ?_ (if_congr ((R.lift hκ).jumpsIn_congr hs false).symm rfl rfl) rfl
    simp only [ht, hp, hp.kindFlip.1]

variable (heq : ∀ k ℓ p, c (ℓ, translateRegion k p) = k * c (ℓ, p))
include heq

omit hc in
open scoped Classical in
/-- Over each segment below one has value one: the places where it is one are finitely many. -/
theorem finite_markValue [Finite τ] :
    {p | (N.lift hκ).IsRegion p.1 p.2 ∧ (R.lift hκ).markValue c false 1 p ≠ 0}.Finite := by
  classical
  have hval : ∀ p, (R.lift hκ).markValue c false 1 p ≠ 0 → c (false, p) = 1 := fun p hp =>
    by_contra fun h => hp (if_neg fun e => h e.2)
  have hbelow : {q : CellFlag x × ℕ | N.IsRegion q.1 q.2}.Finite :=
    (finite_regions (N := N) Set.finite_univ).subset fun q hq => ⟨trivial, hq⟩
  refine Set.Finite.of_finite_image (f := fun p => (flagBelow p.1, p.2))
    (hbelow.subset ?_) fun p hp q hq e => ?_
  · rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    exact (N.isRegion_lift hκ p.1 p.2).1 hp
  · obtain ⟨k, hk⟩ := exists_eq_translate (congrArg Prod.fst e :)
    have hq' : q = translateRegion k p := Prod.ext hk (congrArg Prod.snd e).symm
    have h₁ := hval q hq.2
    rw [hq', heq, hval p hp.2, mul_one] at h₁
    rw [hq', h₁, translateRegion_one]

omit hc in
/-- The marked ends are finitely many. -/
theorem finite_markedEnds [Finite τ] : (R.markedEnds hκ c).Finite := by
  classical
  refine ((finite_markValue (R := R) hκ heq).image fun p => p).union
    ((finite_markValue (R := R) hκ heq).image fun p => (p.1, p.2 - 1)) |>.subset ?_
  rintro p ⟨hk, hj, hv⟩
  have hon := hj.mem_presentSide.1
  have hreg := (N.lift hκ).isRegion_traceSide hk.isTrace (presentSide ((R.lift hκ).mem false) p)
  have hne : (R.lift hκ).markValue c false 1
      (traceSide p (presentSide ((R.lift hκ).mem false) p)) ≠ 0 := by
    rw [markValue, if_pos ⟨hon, hv⟩]
    exact one_ne_zero
  unfold traceSide at hreg hne
  split_ifs at hreg hne
  · exact Or.inl ⟨p, ⟨hreg, hne⟩, rfl⟩
  · exact Or.inr ⟨(p.1, p.2 + 1), ⟨hreg, hne⟩, by simp⟩

/-- The changes across the faces are a chain. -/
theorem isTraceChain_valueChain [Finite τ] :
    (N.lift hκ).IsTraceChain (R.lift hκ).keptEnds (R.valueChain hκ c) where
  finite := by
    refine ((Set.finite_univ (α := Fin 3)).prod
      (finite_markedEnds (R := R) hκ heq)).subset fun i hi => ?_
    rw [Set.mem_ofPred_eq, valueChain_eq hκ hc] at hi
    exact ⟨Set.mem_univ _, (by_contra fun h => hi (if_neg fun e => h e.2))⟩
  support j p hp := by
    rw [valueChain_eq hκ hc] at hp
    obtain ⟨rfl, hk, hj, -⟩ : j = 2 ∧ p ∈ R.markedEnds hκ c :=
      by_contra fun h => hp (if_neg h)
    exact ⟨hk, hk.isTrace, hj⟩
  flip j p hp := by
    classical
    by_cases hj : j = 2
    · subst hj
      unfold valueChain
      have e : (N.lift hκ).kindFlip 2 p =
          ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) p.1, p.2) := (kindFlip_apply p).2.2
      have hp' := hp.kindFlip.1
      rw [if_pos (And.intro rfl hp), if_pos (And.intro rfl hp'), e]
      obtain ⟨h₁, h₂⟩ := surrounds_of_crossesSide (show CrossesSide p.1 (N.lift hκ).arc
        (N.lift hκ).point p.2 from hp)
      rw [hc.markValue_sheetFlip false 1 h₁, hc.markValue_sheetFlip false 1 h₂]
    · simp [valueChain, hj]

omit heq in
open scoped Classical in
/-- **The chain of one tetrahedron**, with the marked ends in it as ends. -/
theorem exists_endChain (hT : (R.lift hκ).IsTight)
    (hsurf : IsExactSurface (endPerm (liftCoordinates G x))
      (TetrahedralGluing.sidePerm (liftCoordinates G x))
      ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx))) (T : τ × G) :
    ∃ w, (N.lift hκ).IsTraceChain (R.lift hκ).keptEnds w ∧ ∀ r, chainEnds w r =
      if r.1.tetrahedron = T ∧ r ∈ R.markedEnds hκ c then 1 else 0 := by
  let S := ((R.lift hκ).endsIn false T).filter fun p => p ∈ R.markedEnds hκ c
  obtain ⟨w, hw, hends⟩ := exists_isTraceChain_ends (J := (R.lift hκ).keptEnds)
    (fun p q => keptEnds_closed p q) S
    (fun p hp => by
      obtain ⟨-, hk, hj⟩ := mem_endsIn.1 (Finset.mem_filter.1 hp).1
      exact ⟨hk.isTrace, hj⟩)
    fun p hp => by
      obtain ⟨-, hk, hj⟩ := mem_endsIn.1 (Finset.mem_filter.1 hp).1
      have h := hc.sum_endsIn_class hT hsurf T 1 hk.isTrace hj
      rw [Finset.filter_comm, Finset.natCast_card_filter]
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨-, hk', hj'⟩ := mem_endsIn.1 (Finset.mem_filter.1 hq).1
      exact if_congr ⟨fun e => e.2.2, fun e => ⟨hk', hj', e⟩⟩ rfl rfl
  refine ⟨w, hw, fun r => (hends r).trans (if_congr ?_ rfl rfl)⟩
  simp only [S, Finset.mem_filter, mem_endsIn]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2⟩⟩

omit heq in
/-- **The chains of the tetrahedra close up the changes across the faces.** -/
theorem chainEnds_valueChain_add (𝒯 : Finset (τ × G))
    (h𝒯 : ∀ p ∈ R.markedEnds hκ c, p.1.tetrahedron ∈ 𝒯)
    {w : τ × G → Fin 3 → CellFlag (liftCoordinates G x) × ℕ → ZMod 2}
    [∀ T r, Decidable (r.1.tetrahedron = T ∧ r ∈ R.markedEnds hκ c)]
    (hw : ∀ T r, chainEnds (w T) r =
      if r.1.tetrahedron = T ∧ r ∈ R.markedEnds hκ c then 1 else 0)
    (r : CellFlag (liftCoordinates G x) × ℕ) :
    chainEnds (R.valueChain hκ c + ∑ T ∈ 𝒯, w T) r = 0 := by
  classical
  simp only [chainEnds, Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := 𝒯)]
  simp only [chainEnds] at hw
  simp only [hw, valueChain_eq hκ hc]
  by_cases h : r ∈ R.markedEnds hκ c
  · simp [h, h𝒯 r h, Finset.sum_ite_eq]
    decide
  · simp [h]

omit hc in
open scoped Classical in
/-- **Moved into the first copy they close up the changes of the kept layer.** -/
theorem chainEnds_visitChain_add (𝒯 : Finset (τ × G))
    (h𝒯 : ∀ p ∈ R.markedEnds hκ c, p.1.tetrahedron ∈ 𝒯)
    {w : τ × G → Fin 3 → CellFlag (liftCoordinates G x) × ℕ → ZMod 2}
    (hw : ∀ T r, chainEnds (w T) r =
      if r.1.tetrahedron = T ∧ r ∈ R.markedEnds hκ c then 1 else 0)
    (r : CellFlag (liftCoordinates G x) × ℕ) :
    chainEnds (R.visitChain hκ + ∑ T ∈ 𝒯, fun j p => w T j (translateRegion T.2 p)) r = 0 := by
  simp only [chainEnds, Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := 𝒯)]
  simp only [chainEnds] at hw
  simp only [hw]
  have hterm : ∀ T : τ × G, ((translateRegion T.2 r).1.tetrahedron = T ∧
      translateRegion T.2 r ∈ R.markedEnds hκ c) ↔
      (r.1.tetrahedron.2 = 1 ∧ r.1.tetrahedron.1 = T.1 ∧ (N.lift hκ).CrossesKind 2 r ∧
        jumpsIn ((R.lift hκ).mem false) r ∧
          T.2 = (c (false, traceSide r (presentSide ((R.lift hκ).mem false) r)))⁻¹) := by
    intro T
    have hjump : jumpsIn ((R.lift hκ).mem false) (translateRegion T.2 r) ↔
        jumpsIn ((R.lift hκ).mem false) r := Iff.rfl
    have htet : (translateRegion T.2 r).1.tetrahedron = T ↔
        r.1.tetrahedron.2 = 1 ∧ r.1.tetrahedron.1 = T.1 :=
      ⟨fun h => ⟨mul_eq_left.1 (congrArg Prod.snd h :), (congrArg Prod.fst h :)⟩,
        fun h => Prod.ext h.2 ((congrArg (T.2 * ·) h.1).trans (mul_one _))⟩
    simp only [markedEnds, Set.mem_ofPred_eq, crossesKind_translate, hjump,
      value_translateRegion hκ heq, htet, and_assoc, mul_eq_one_iff_eq_inv]
  have hvisit : ∑ j, R.visitChain hκ j r =
      if r.1.tetrahedron.2 = 1 ∧ (N.lift hκ).CrossesKind 2 r ∧
        jumpsIn ((R.lift hκ).mem false) r then 1 else 0 := by
    have h := sum_crossesKind (N := N.lift hκ) r
    rw [Fin.sum_univ_three] at h
    simp only [visitChain, Fin.sum_univ_three, kept_change hκ]
    by_cases h₁ : r.1.tetrahedron.2 = 1 <;> by_cases h₂ : jumpsIn ((R.lift hκ).mem false) r <;>
      simp [h₁, h₂] at h ⊢
    revert h
    split_ifs <;> decide
  rw [hvisit]
  simp only [hterm]
  by_cases hr : r.1.tetrahedron.2 = 1 ∧ (N.lift hκ).CrossesKind 2 r ∧
      jumpsIn ((R.lift hκ).mem false) r
  · obtain ⟨h₁, h₂, h₃⟩ := hr
    set T₀ : τ × G := (r.1.tetrahedron.1,
      (c (false, traceSide r (presentSide ((R.lift hκ).mem false) r)))⁻¹) with hT₀
    have hmem : T₀ ∈ 𝒯 := by
      obtain ⟨htet, hin⟩ := (hterm T₀).2 ⟨h₁, rfl, h₂, h₃, rfl⟩
      exact htet ▸ h𝒯 _ hin
    rw [if_pos ⟨h₁, h₂, h₃⟩, Finset.sum_eq_single T₀ (fun T _ hT => if_neg fun e =>
      hT (Prod.ext e.2.1.symm e.2.2.2.2)) (fun h => absurd hmem h),
      if_pos ⟨h₁, rfl, h₂, h₃, rfl⟩]
    decide
  · rw [if_neg hr, zero_add]
    exact Finset.sum_eq_zero fun T _ => if_neg fun e => hr ⟨e.1, e.2.2.1, e.2.2.2.1⟩

end Regluing

end NormalSurfaces.Haken.Naming
