/-
A part of a compression of key below minus four makes the rim of the disc null.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.DualKey
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.RimParts
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.RimValues
import Canon.Lemmas.NormalSurfaces.Knottedness.CutSphere

/-!
# Rims that bound spheres with a copy of the disc

If a part of the regions pushed off by a compression holds one copy of the disc and has key
below minus four, then its dual surface has Euler characteristic two: it is a sphere without
boundary. The edges inside the part lie on the one circle of the rim, so the sphere cut along
them has potentials for every flat labelling, and these carry the values of the polygons along
the rim.

## Main results

* `NormalSurfaces.Knottedness.PatternedComplex.Pattern.eqvGen_inner_flags`: the edges inside
  are on one circle.
* `NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsCompressor.isRimNull_of_part`.
* `NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsCompressor.complexity_compressed_lt`:
  compressions along such discs lower the complexity.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex}

namespace Pattern

section Circle

variable {D : C.Pattern} {L M : Finset (Fin (C.cut D).size)}

/-- **The edges inside a part with one copy of a disc lie on one circle.** -/
theorem eqvGen_inner_flags (h : (C.cut D).IsPushable M) (hp : (C.cut D).IsPushablePart L M)
    (hD : D.IsDisc) {q₀ : Point D.count} (hq₀ : cutEquiv D (.beside q₀) ∈ M)
    (hq₁ : cutEquiv D (.beside (D.flipPoint q₀)) ∉ M)
    (halong : ∀ q, cutEquiv D (.along q) ∈ L ↔ C.kind q.1 ≠ .glued)
    (hseg : ∀ y, cutEquiv D (.seg y) ∈ L → cutEquiv D (D.cutFlip (.seg y)) ∉ L) :
    ∀ x ∈ {x : {d // d ∈ M} × Bool | (C.cut D).flip x.1.1 ∈ M},
      ∀ y ∈ {x : {d // d ∈ M} × Bool | (C.cut D).flip x.1.1 ∈ M},
      Relation.EqvGen (fun a b =>
        a ∈ {x : {d // d ∈ M} × Bool | (C.cut D).flip x.1.1 ∈ M} ∧
        b ∈ {x : {d // d ∈ M} × Bool | (C.cut D).flip x.1.1 ∈ M} ∧
          (b = dualEnd M a ∨ circleSetoid h.dualSide h.dualAcross a b)) x y := by
  classical
  set K := {x : {d // d ∈ M} × Bool | (C.cut D).flip x.1.1 ∈ M}
  set R := fun a b =>
    a ∈ K ∧ b ∈ K ∧ (b = dualEnd M a ∨ circleSetoid h.dualSide h.dualAcross a b)
  have hnot := beside_flipPoint_mem_iff_not hp hD.1 hq₀ hq₁
  have harc := beside_arc_mem_iff_not hp hD.1 hq₀ hq₁
  -- the flag of a point on the side of the copy there
  let g : Point D.count → {d // d ∈ M} × Bool := fun q =>
    if hq : cutEquiv D (.beside q) ∈ M then (⟨_, hq⟩, true)
    else (⟨_, (harc q).2 hq⟩, false)
  have hg₁ : ∀ q (hq : cutEquiv D (.beside q) ∈ M), g q = (⟨_, hq⟩, true) :=
    fun q hq => dif_pos hq
  have hg₀ : ∀ q (hq : cutEquiv D (.beside q) ∉ M), g q = (⟨_, (harc q).2 hq⟩, false) :=
    fun q hq => dif_neg hq
  have harcg : ∀ q, g (D.arc q) = dualEnd M (g q) := fun q => by
    by_cases hq : cutEquiv D (.beside q) ∈ M
    · rw [hg₁ q hq, hg₀ _ fun e => (harc q).1 e hq]
      refine Prod.ext (Subtype.ext ?_) rfl
      show cutEquiv D (.beside (D.arc (D.arc q))) = cutEquiv D (.beside q)
      rw [D.arc_arc]
    · rw [hg₀ q hq, hg₁ _ ((harc q).2 hq)]
      rfl
  have hflipg : ∀ q, circleSetoid h.dualSide h.dualAcross (g q) (g (D.flipPoint q)) := fun q => by
    have key : ∀ r, cutEquiv D (.beside r) ∈ M →
        circleSetoid h.dualSide h.dualAcross (g r) (g (D.flipPoint r)) := fun r hr => by
      have e : h.dualSide (g r) = g (D.flipPoint r) := by
        rw [hg₁ r hr, hg₀ _ fun e => (hnot r).1 e hr]
        exact Prod.ext (Subtype.ext (cut_next D _)) rfl
      exact e ▸ circleSetoid_left _ _ _
    by_cases hq : cutEquiv D (.beside q) ∈ M
    · exact key q hq
    · have := key _ ((hnot q).2 hq)
      rw [D.flipPoint_flipPoint] at this
      exact Setoid.symm' _ this
  have hglueg : ∀ q, circleSetoid h.dualSide h.dualAcross (g q) (g (D.gluePoint q)) := fun q => by
    by_cases hk : C.kind q.1 = .glued
    swap
    · rw [D.gluePoint_eq_self hk]
    have key : ∀ r, C.kind r.1 = .glued → cutEquiv D (.beside r) ∈ M →
        circleSetoid h.dualSide h.dualAcross (g r) (g (D.gluePoint r)) := fun r hr hm => by
      have hflip : (C.cut D).flip (cutEquiv D (.beside r)) ∉ M := fun e => by
        rw [cut_flip] at e
        exact (halong r).1 (hp.subset e) hr
      have e : h.dualAcross (g r) = g (D.gluePoint r) := by
        rw [hg₁ r hm,
          hg₀ _ fun e => (beside_gluePoint_mem_iff_not hp hD.1 hq₀ hq₁ hr).1 e hm]
        rw [h.dualAcross_of_glued (x := (⟨_, hm⟩, true)) hflip (by
          rw [cut_flip, cut_kind]
          exact hr)]
        refine Prod.ext (Subtype.ext ?_) rfl
        show (C.cut D).flip ((C.cut D).glue ((C.cut D).flip (cutEquiv D (.beside r)))) =
          cutEquiv D (.beside (D.arc (D.gluePoint r)))
        rw [cut_flip, cut_glue, cut_flip]
        simp only [cutFlip, cutGlue, if_pos hr, D.arc_gluePoint]
      exact e ▸ circleSetoid_right _ _ _
    by_cases hq : cutEquiv D (.beside q) ∈ M
    · exact key q hk hq
    · have := key (D.gluePoint q) (by rw [D.fst_gluePoint, C.kind_glue, hk])
        ((beside_gluePoint_mem_iff_not hp hD.1 hq₀ hq₁ hk).2 hq)
      rw [D.gluePoint_gluePoint] at this
      exact Setoid.symm' _ this
  have hcircle : circleSetoid D.flipPoint D.gluePoint ≤
      (circleSetoid h.dualSide h.dualAcross).comap g :=
    circleSetoid_le hflipg hglueg
  have hrim : ∀ q, C.kind q.1 ≠ .glued → g q ∈ K := fun q hk => by
    have : ∀ r (hr : cutEquiv D (.beside r) ∈ M), C.kind r.1 ≠ .glued →
        (C.cut D).flip (cutEquiv D (.beside r)) ∈ M := fun r hr hkr =>
      hp.flip_mem _ hr (by rw [cut_flip]; exact (halong r).2 hkr)
    by_cases hq : cutEquiv D (.beside q) ∈ M
    · rw [hg₁ q hq]
      exact this q hq hk
    · rw [hg₀ q hq]
      exact this (D.arc q) ((harc q).2 hq) (by rwa [D.kind_arc])
  have hfixed : ∀ q : Point D.count, D.gluePoint q = q ↔ C.kind q.1 ≠ .glued := fun q =>
    ⟨fun e hk => (C.glue_ne_iff q.1).2 hk (by rw [← D.fst_gluePoint, e]), D.gluePoint_eq_self⟩
  have hone : ∀ q r, C.kind q.1 ≠ .glued → C.kind r.1 ≠ .glued →
      Relation.EqvGen R (g q) (g r) := fun q r hq hr => by
    have := D.isBorderedSurface.boundarySetoid_of_eulerChar_eq_one hD.1.flags hD.2.1
      ((hfixed q).2 hq) ((hfixed r).2 hr)
    clear hq hr
    induction this with
    | rel a c e =>
      obtain ⟨ha, hc, e⟩ := e
      refine .rel _ _ ⟨hrim a ((hfixed a).1 ha), hrim c ((hfixed c).1 hc), ?_⟩
      rcases e with rfl | e
      exacts [Or.inl (harcg a), Or.inr (hcircle e)]
    | refl a => exact .refl _
    | symm a c _ ih => exact .symm _ _ ih
    | trans a c d _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hnear : ∀ x ∈ K, ∃ q, C.kind q.1 ≠ .glued ∧ Relation.EqvGen R x (g q) := by
    have hcopy : ∀ q (hq : cutEquiv D (.beside q) ∈ M) (e : Bool),
        (C.cut D).flip (cutEquiv D (.beside q)) ∈ M →
          C.kind q.1 ≠ .glued ∧ Relation.EqvGen R (⟨_, hq⟩, e) (g q) := fun q hq e hin => by
      have hk := (halong q).1 (hp.subset (by rwa [cut_flip] at hin))
      refine ⟨hk, ?_⟩
      rw [hg₁ q hq]
      cases e
      · exact .rel _ _ ⟨hin, hin, Or.inl rfl⟩
      · exact .refl _
    rintro ⟨⟨d, hd⟩, e⟩ (hx : (C.cut D).flip d ∈ M)
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
    rcases u with y | q | q
    · rw [cut_flip] at hx
      exact absurd (hp.subset hx) (hseg y (hp.subset hd))
    · have hb : cutEquiv D (.beside q) ∈ M := by rwa [cut_flip] at hx
      have hback : (C.cut D).flip (cutEquiv D (.beside q)) ∈ M := by rwa [cut_flip]
      obtain ⟨hk, hrel⟩ := hcopy q hb (!e) hback
      refine ⟨q, hk, .trans _ _ _ (.rel _ _ ⟨hx, hback, Or.inr ?_⟩) hrel⟩
      have e' : h.dualAcross (⟨_, hd⟩, e) = (⟨_, hb⟩, !e) := by
        rw [h.dualAcross_of_mem (x := (⟨_, hd⟩, e)) hx]
        exact Prod.ext (Subtype.ext (cut_flip D _)) rfl
      exact e' ▸ circleSetoid_right _ _ _
    · exact ⟨q, hcopy q hd e hx⟩
  intro x hx y hy
  obtain ⟨q, hq, e⟩ := hnear x hx
  obtain ⟨r, hr, e'⟩ := hnear y hy
  exact .trans _ _ _ e (.trans _ _ _ (hone q r hq hr) (.symm _ _ e'))

end Circle

variable {P : C.Pattern} {D : (C.cut P).Pattern} {s : Point P.count → Bool} {b : Bool}

namespace IsCompressor

variable (h : IsCompressor D s b)
include h

/-- The sides of the disc in the regions pushed off are at its points in lakes. -/
theorem along_mem_pushSet_iff (q : Point D.count) :
    cutEquiv D (.along q) ∈ pushSet D s b ↔ (C.cut P).kind q.1 ≠ .glued := by
  rw [mem_pushSet]
  show OnSide s b ((cutEquiv P).symm q.1) ↔ _
  refine ⟨fun e hk => ?_, fun hk => ?_⟩
  · obtain ⟨v, hv⟩ := (cutEquiv P).surjective q.1
    rw [← hv, Equiv.symm_apply_apply] at e
    rw [← hv, cut_kind] at hk
    rcases v with x | p | p
    exacts [e, e, RegionKind.noConfusion hk]
  · obtain ⟨p, hp⟩ := h.lake q hk
    rw [hp, Equiv.symm_apply_apply]
    exact h.side q p hp

/-- **A part of key below minus four with one copy of the disc makes the rim null.** -/
theorem isRimNull_of_part (hD : D.IsDisc) {M : Finset (Fin ((C.cut P).cut D).size)}
    (hp : ((C.cut P).cut D).IsPushablePart (pushSet D s b) M) (hM : ∀ x y, IsJoined M x y)
    {q₀ : Point D.count} (hq₀ : cutEquiv D (.beside q₀) ∈ M)
    (hq₁ : cutEquiv D (.beside (D.flipPoint q₀)) ∉ M)
    (hkey : pushoffKey (hp.pushable h.isPushable) < -4) : IsRimNull D := by
  classical
  intro G _ ψ hψ
  let hm := hp.pushable h.isPushable
  set r₀ := dualEnd M
  set r₁ := hm.dualSide
  set r₂ := hm.dualAcross
  have hB : IsBorderedSurface r₀ r₁ r₂ := hm.isBorderedSurface_dual
  have hconn : FlagSurface.IsConnected r₀ r₁ r₂ := hm.isConnected_dual hM
  have hlow := hm.neg_pushoffKey_le_dual (hp.free h.free_pushSet) (hp.isPure h.isPure_pushSet)
  have hne₂ : ∀ x, r₂ x ≠ x := fun x e => by
    have := hB.eulerChar_le_one hconn e
    change -pushoffKey hm ≤ 4 * FlagSurface.eulerChar r₀ r₁ r₂ at hlow
    change pushoffKey hm < -4 at hkey
    omega
  have hF : IsFlagSurface r₀ r₁ r₂ :=
    ⟨hB.invol₀, hB.invol₁, hB.invol₂, hB.ne₀, hB.ne₁, hne₂, hB.comm, hB.ne₀₂⟩
  have hχ : FlagSurface.eulerChar r₀ r₁ r₂ = 2 := by
    refine le_antisymm (hF.eulerChar_le_two hconn) ?_
    change -pushoffKey hm ≤ 4 * FlagSurface.eulerChar r₀ r₁ r₂ at hlow
    change pushoffKey hm < -4 at hkey
    omega
  have hseg : ∀ y, cutEquiv D (.seg y) ∈ pushSet D s b →
      cutEquiv D (D.cutFlip (.seg y)) ∉ pushSet D s b := fun y hy => by
    rw [h.pushSet_eq, mem_compressedRegions] at hy ⊢
    exact (h.coorientation.isLakeSheet_sheetLakes (b := !b)).apart _ hy
  -- the flags at edges inside, and the surface cut along them
  let K : Set ({d // d ∈ M} × Bool) := {x | ((C.cut P).cut D).flip x.1.1 ∈ M}
  have hr₂ : ∀ x, r₂ x ∈ K ↔ x ∈ K := by
    have key : ∀ x, x ∈ K → r₂ x ∈ K := fun x hx => by
      show ((C.cut P).cut D).flip (hm.dualAcross x).1.1 ∈ M
      rw [hm.dualAcross_of_mem (show ((C.cut P).cut D).flip x.1.1 ∈ M from hx),
        PatternedComplex.flip_flip]
      exact x.1.2
    exact fun x => ⟨fun hx => hB.invol₂ x ▸ key _ hx, key x⟩
  have hs₂ : Function.Involutive fun x => if x ∈ K then x else r₂ x := fun x => by
    by_cases hx : x ∈ K
    · simp [if_pos hx]
    · simp [if_neg hx, if_neg (mt (hr₂ x).1 hx), hB.invol₂]
  let s₂ := hs₂.toPerm _
  have hin : ∀ x ∈ K, s₂ x = x := fun x hx => if_pos hx
  have hout : ∀ x ∉ K, s₂ x = r₂ x := fun x hx => if_neg hx
  have hS : IsBorderedSurface r₀ r₁ s₂ := by
    refine { hB with invol₂ := hs₂, comm := fun x => ?_, ne₀₂ := fun x => ?_ }
    · by_cases hx : x ∈ K
      · rw [hin x hx, hin _ (show r₀ x ∈ K from hx)]
      · rw [hout x hx, hout _ (show r₀ x ∉ K from hx), hB.comm]
    · by_cases hx : x ∈ K
      · rw [hin x hx]
        exact hB.ne₀ x
      · rw [hout x hx]
        exact hB.ne₀₂ x
  have hσ₂ : ∀ x, (r₂ x).2 = !x.2 := fun x => by
    by_cases hx : ((C.cut P).cut D).flip x.1.1 ∈ M
    · exact congrArg Prod.snd (hm.dualAcross_of_mem hx)
    · exact congrArg Prod.snd (hm.dualAcross_of_glued hx
        (by_contra fun hk => hne₂ x (hm.dualAcross_eq_self hx hk)))
  -- the values on the flags
  obtain ⟨mid, hmid⟩ := hψ.exists_midValue
  let dart : {d // d ∈ M} × Bool → D.CutDart := fun x => (cutEquiv D).symm x.1.1
  let val : {d // d ∈ M} × Bool → G := fun x => rimValue ψ D mid (dart x) x.2
  have hpush : ∀ x, InPushSet D s b (dart x) := fun x =>
    (mem_pushSet D s b _).1 (by simpa [dart] using hp.subset x.1.2)
  have hval₁ : ∀ x, val (r₁ x) = val x := by
    have key : ∀ d (hd : d ∈ M), val (r₁ (⟨d, hd⟩, true)) = val (⟨d, hd⟩, true) :=
      fun d hd => by
      show rimValue ψ D mid ((cutEquiv D).symm (((C.cut P).cut D).next d)) false =
        rimValue ψ D mid ((cutEquiv D).symm d) true
      obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
      rw [cut_next, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact rimValue_cutNext hψ ((mem_pushSet D s b _).1 (hp.subset hd))
    rintro ⟨⟨d, hd⟩, _ | _⟩
    · have := key _ (r₁ (⟨d, hd⟩, false)).1.2
      rw [show ((⟨_, (r₁ (⟨d, hd⟩, false)).1.2⟩, true) : {d // d ∈ M} × Bool) =
        r₁ (⟨d, hd⟩, false) from rfl, hB.invol₁] at this
      exact this.symm
    · exact key d hd
  have hside : ∀ x, (val (s₂ x))⁻¹ * val (r₀ (s₂ x)) = (val x)⁻¹ * val (r₀ x) := by
    intro x
    by_cases hx : x ∈ K
    · rw [hin x hx]
    rw [hout x hx]
    have hflip : ((C.cut P).cut D).flip x.1.1 ∉ M := hx
    have hk : ((C.cut P).cut D).kind (((C.cut P).cut D).flip x.1.1) = .glued := by
      by_contra hk
      exact hne₂ x (hm.dualAcross_eq_self hflip hk)
    have e : r₂ x = (⟨((C.cut P).cut D).flip (((C.cut P).cut D).glue
        (((C.cut P).cut D).flip x.1.1)), (hm.flip_glue_mem _).2 (by
          rw [PatternedComplex.flip_flip]; exact x.1.2)⟩, !x.2) := hm.dualAcross_of_glued hflip hk
    rw [e]
    obtain ⟨⟨d, hd⟩, t⟩ := x
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
    simp only [cut_flip, cut_kind] at hk
    have hu := hpush (⟨_, hd⟩, t)
    simp only [dart, Equiv.symm_apply_apply] at hu
    have hoff : ¬ InPushSet D s b (D.cutFlip u) := fun e => hflip (hp.flip_mem _ hd (by
      rw [cut_flip, mem_pushSet]
      exact e))
    have key := rimValue_across hψ hmid hu hoff hk
    show (rimValue ψ D mid ((cutEquiv D).symm (((C.cut P).cut D).flip (((C.cut P).cut D).glue
        (((C.cut P).cut D).flip (cutEquiv D u))))) (!t))⁻¹ *
      rimValue ψ D mid ((cutEquiv D).symm (((C.cut P).cut D).flip (((C.cut P).cut D).glue
        (((C.cut P).cut D).flip (cutEquiv D u))))) (!!t) =
        (rimValue ψ D mid ((cutEquiv D).symm (cutEquiv D u)) t)⁻¹ *
          rimValue ψ D mid ((cutEquiv D).symm (cutEquiv D u)) (!t)
    simp only [cut_flip, cut_glue, Equiv.symm_apply_apply]
    cases t
    · exact key
    · simpa using congrArg (·⁻¹) key
  obtain ⟨φ, hφ₁, hφ₂, hφ₀⟩ :=
    exists_potential_cut hF hS hconn hχ (⟨_, hq₀⟩, false)
    (σ := fun x => x.2) (fun _ => rfl)
    (fun x => by obtain ⟨_, _ | _⟩ := x <;> rfl) hσ₂ hin hout (fun x hx => hx)
    (fun x hx => (hr₂ x).2 hx)
    (eqvGen_inner_flags hm hp hD hq₀ hq₁ h.along_mem_pushSet_iff hseg) hval₁ hside
  -- carrying the values of the polygons to those of the potential
  let lift : {d // d ∈ M} × Bool → G := fun x => φ x * (val x)⁻¹
  have hlift₀ : ∀ x, lift (r₀ x) = lift x := fun x => by
    have := hφ₀ x
    rw [inv_mul_eq_iff_eq_mul] at this
    simp only [lift, this]
    group
  have hlift₁ : ∀ x, lift (r₁ x) = lift x := fun x => by simp only [lift, hφ₁, hval₁]
  let carry : D.CutDart → G := fun u =>
    if hu : cutEquiv D u ∈ M then lift (⟨_, hu⟩, false) else 1
  have hcarry : ∀ u (hu : cutEquiv D u ∈ M) t, carry u = lift (⟨_, hu⟩, t) :=
    fun u hu t => by
    simp only [carry, dif_pos hu]
    cases t
    · rfl
    · exact (hlift₀ (⟨_, hu⟩, false)).symm
  have hcarryNext : ∀ u, cutEquiv D u ∈ M → carry (D.cutNext u) = carry u := fun u hu => by
    have hn : cutEquiv D (D.cutNext u) ∈ M := by rwa [← cut_next, hp.next_mem]
    rw [hcarry u hu true, hcarry _ hn false, ← hlift₁ (⟨_, hu⟩, true)]
    exact congrArg lift (Prod.ext (Subtype.ext (cut_next D u).symm) rfl)
  let lam : Point D.count → G := fun q =>
    if cutEquiv D (.beside q) ∈ M then carry (.along q) else carry (.along (D.arc q))
  have harc := beside_arc_mem_iff_not hp hD.1 hq₀ hq₁
  have hnot := beside_flipPoint_mem_iff_not hp hD.1 hq₀ hq₁
  refine ⟨lam, fun q p hqp => ⟨?_, ?_⟩⟩
  · by_cases hq : cutEquiv D (.beside q) ∈ M
    · simp only [lam, if_pos hq, if_neg fun e => (harc q).1 e hq, D.arc_arc]
    · simp only [lam, if_neg hq, if_pos ((harc q).2 hq)]
  -- across an edge of the surface
  have hglued : ∀ q p, q.1 = cutEquiv P (.beside p) →
      (C.cut P).kind (D.flipPoint q).1 = .glued ∧ C.kind p.1 = .glued := fun q p hqp => by
    have e : (D.flipPoint q).1 = cutEquiv P (.along p) := by
      rw [D.fst_flipPoint, hqp, cut_flip]
      rfl
    have hk : (C.cut P).kind (D.flipPoint q).1 = .glued := by
      by_contra hk
      obtain ⟨p', hp'⟩ := h.lake _ hk
      simpa using (cutEquiv P).injective (e.symm.trans hp')
    exact ⟨hk, by rwa [e, cut_kind] at hk⟩
  have hto : ∀ q p, q.1 = cutEquiv P (.beside p) →
      (D.flipPoint (D.gluePoint (D.flipPoint q))).1 =
        cutEquiv P (.beside (P.gluePoint (P.arc p))) := fun q p hqp => by
    rw [D.fst_flipPoint, D.fst_gluePoint, D.fst_flipPoint, hqp, cut_flip, cut_glue, cut_flip]
    simp only [cutFlip, cutGlue, if_pos (hglued q p hqp).2]
  have hcopy : ∀ q p, q.1 = cutEquiv P (.beside p) →
      (cutEquiv D (.beside (D.flipPoint (D.gluePoint (D.flipPoint q)))) ∈ M ↔
        cutEquiv D (.beside q) ∉ M) := fun q p hqp => by
    rw [hnot, beside_gluePoint_mem_iff_not hp hD.1 hq₀ hq₁ (hglued q p hqp).1, hnot, not_not]
  have hmain : ∀ q p, q.1 = cutEquiv P (.beside p) → cutEquiv D (.beside q) ∈ M →
      lam (D.flipPoint (D.gluePoint (D.flipPoint q))) * ψ (P.gluePoint (P.arc p)) =
        lam q * ψ (P.arc p) := fun q p hqp hq => by
    set q' := D.flipPoint (D.gluePoint (D.flipPoint q)) with hq'
    have hrim : ∀ r p, r.1 = cutEquiv P (.beside p) → cutEquiv D (.beside r) ∈ M →
        cutEquiv D (.along r) ∈ M := fun r p hrp hr => by
      have := hp.flip_mem _ hr (by
        rw [cut_flip]
        refine (h.along_mem_pushSet_iff r).2 ?_
        rw [hrp, cut_kind]
        exact RegionKind.noConfusion)
      rwa [cut_flip] at this
    have hq'M : cutEquiv D (.beside (D.arc q')) ∈ M :=
      (harc q').2 fun e => (hcopy q p hqp).1 e hq
    have halq := hrim q p hqp hq
    have halq' : cutEquiv D (.along (D.arc q')) ∈ M := by
      have := hp.flip_mem _ hq'M (by
        rw [cut_flip]
        refine (h.along_mem_pushSet_iff _).2 ?_
        rw [D.kind_arc, hto q p hqp, cut_kind]
        exact RegionKind.noConfusion)
      rwa [cut_flip] at this
    have hnext : D.cutNext (.seg (D.gapBefore q)) = .along q :=
      D.cutNext_seg_eq_along rfl rfl
    have hy : cutEquiv D (.seg (D.gapBefore q)) ∈ M := by
      rw [← hp.next_mem, cut_next, hnext]
      exact halq
    have hy' : cutEquiv D (.seg q'.place) ∈ M := by
      have := (hp.next_mem _).2 halq'
      rwa [cut_next, cutNext.eq_2, D.arc_arc] at this
    have hyflip : ((C.cut P).cut D).flip (cutEquiv D (.seg (D.gapBefore q))) ∉ M := fun e =>
      hseg _ (hp.subset hy) (by rw [cut_flip] at e; exact hp.subset e)
    have hk : (C.cut P).kind (C.cut P |>.flip q.1) = .glued := by
      rw [← D.fst_flipPoint]
      exact (hglued q p hqp).1
    have hcross : s₂ (⟨_, hy⟩, true) = (⟨_, hy'⟩, false) := by
      rw [hout _ hyflip]
      refine (hm.dualAcross_of_glued (x := (⟨_, hy⟩, true)) hyflip (by
        rw [cut_flip, cut_kind]
        exact hk)).trans ?_
      refine Prod.ext (Subtype.ext ?_) rfl
      show ((C.cut P).cut D).flip (((C.cut P).cut D).glue
        (((C.cut P).cut D).flip (cutEquiv D (.seg (D.gapBefore q))))) =
          cutEquiv D (.seg q'.place)
      rw [cut_flip, cut_glue, cut_flip]
      simp only [cutFlip, cutGlue, gapBefore, if_pos hk]
      refine congrArg (fun z => cutEquiv D (CutDart.seg z)) (Place.ext_val ?_ ?_)
      · simp [hq', Point.place]
      · have := q.2.2
        have e₁ := D.val_flipPoint q
        have e₂ := D.val_gluePoint (p := D.flipPoint q) (hglued q p hqp).1
        have e₃ := D.val_flipPoint (D.gluePoint (D.flipPoint q))
        simp only [D.fst_gluePoint, D.fst_flipPoint, D.count_glue, D.count_flip] at e₂ e₃
        simp only [D.count_glue, D.count_flip, Point.place, Fin.val_succ, Fin.val_castSucc]
        show _ = (D.flipPoint (D.gluePoint (D.flipPoint q))).2.1 + 1
        omega
    have hφ : φ (⟨_, hy'⟩, false) = φ (⟨_, hy⟩, true) := hcross ▸ hφ₂ _
    have e₁ : lam q = φ (⟨_, hy⟩, true) * (mid p)⁻¹ := by
      have v : val (⟨_, hy⟩, true) = mid p := by
        show rimValue ψ D mid ((cutEquiv D).symm (cutEquiv D (.seg (D.gapBefore q)))) true = _
        rw [Equiv.symm_apply_apply, rimValue,
          if_pos (show (D.gapBefore q).2.1 < D.count (D.gapBefore q).1 from q.2.2)]
        show newLakeValue mid ((cutEquiv P).symm q.1) = _
        rw [hqp, Equiv.symm_apply_apply]
        rfl
      rw [← v, show lam q = carry (.along q) from if_pos hq, ← hnext, hcarryNext _ hy,
        hcarry _ hy true]
    have e₂ : lam q' = φ (⟨_, hy⟩, true) * (mid (P.gluePoint (P.arc p)))⁻¹ := by
      have v : val (⟨_, hy'⟩, false) = mid (P.gluePoint (P.arc p)) := by
        show rimValue ψ D mid ((cutEquiv D).symm (cutEquiv D (.seg q'.place))) false = _
        rw [Equiv.symm_apply_apply, rimValue,
          if_neg (show ¬ q'.place.2.1 = 0 by simp [Point.place])]
        show newLakeValue mid ((cutEquiv P).symm q'.1) = _
        rw [hto q p hqp, Equiv.symm_apply_apply]
        rfl
      rw [← v, ← hφ, show lam q' = carry (.along (D.arc q')) from
        if_neg fun e => (hcopy q p hqp).1 e hq, ← hcarryNext _ halq', cutNext.eq_2, D.arc_arc,
        hcarry _ hy' false]
    have hA := congrArg (·⁻¹) (hmid p (hglued q p hqp).2)
    simp only [mul_inv_rev, inv_inv] at hA
    rw [e₁, e₂, mul_assoc, hA, ← mul_assoc]
  by_cases hq : cutEquiv D (.beside q) ∈ M
  · exact hmain q p hqp hq
  have hk := (hglued q p hqp).1
  have := hmain _ _ (hto q p hqp) ((hcopy q p hqp).2 hq)
  rw [D.flipPoint_flipPoint, D.gluePoint_gluePoint, D.flipPoint_flipPoint,
    show P.gluePoint (P.arc (P.gluePoint (P.arc p))) = p by
      rw [P.arc_gluePoint, P.arc_arc, P.gluePoint_gluePoint]] at this
  calc lam (D.flipPoint (D.gluePoint (D.flipPoint q))) * ψ (P.gluePoint (P.arc p))
      = lam q * ψ p * ((ψ (P.gluePoint (P.arc p)))⁻¹ *
          ψ (P.arc (P.gluePoint (P.arc p))))⁻¹ := by
        rw [this]
        group
    _ = lam q * ψ (P.arc p) := by
        rw [hψ.step_glue p]
        group

/-- **A compression along a disc with a rim that is not null lowers the complexity.** -/
theorem complexity_compressed_lt (hD : D.IsDisc) (hmark : ∀ d, C.mark d = false)
    (hess : ¬ IsRimNull D) : h.compressed.complexity < P.complexity :=
  h.complexity_compressed_lt_of_forall_key hD hmark fun _ hp hj _ hq₀ hq₁ =>
    le_of_not_gt fun hlt => hess (h.isRimNull_of_part hD hp hj hq₀ hq₁ hlt)

end IsCompressor

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
