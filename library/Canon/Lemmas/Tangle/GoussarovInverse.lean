/-
String links have inverses up to γ_n-equivalence.
-/
import Canon.Lemmas.Tangle.GammaCongruence
import Canon.Lemmas.Tangle.ShortCircuitScalar
import Canon.Lemmas.Tangle.ZigzagLift

/-!
# Inverses of string links up to γ-equivalence

The theorem of Goussarov and Habiro for string links: stacking makes the γ_{n+1}-equivalence
classes of string links on `m` strands a group.

A string link is the short-circuit closure of a stable pure braid `z`. The closure of `z` on top of
the closure of `z⁻¹` is the closure of a product of `z` and of `z⁻¹`, moved past the bends of the
other closure. Moving an element of a term of the lower central series past a bend changes it only
by elements of the same term that can be put on top, or below, without changing closures. So, if `z`
is in the term `e`, the stacked closures are the closure of an element of the term `e + 1`, and by
induction they have an inverse.

## Main definitions and results

* `TangleB.FT.bandBraid`: the pure braids that are closed to string links.
* `TangleB.FT.IsTop`, `TangleB.FT.IsBottom`, `TangleB.FT.Slides`: elements that do not change
  closures, and elements that differ by them.
* `TangleB.FT.exists_slides_zigzagIns`: an element moved past the bends of another closure.
* `TangleB.FT.exists_comp_eqvGen_id`: every string link has an inverse up to γ_{n+1}-equivalence.

## See more

* S. Chmutov, S. Duzhin, J. Mostovoy, *Introduction to Vassiliev knot invariants*, Chapter 12
-/

open CategoryTheory MonoidalCategory
open scoped commutatorElement

namespace TangleB.FT

open Pivotal

section Lifts

variable {n N : ℕ} {v w : FT} {c : v ⟶ w} {d : w ⟶ v}

/-- If all pure braids pass through `c` and `d`, those in a term of the lower central series pass as
elements of the same term. -/
theorem Lifts.exists_mem_lowerCentralSeries (h : Lifts c d) (hn : len v = n) (hN : len w = N)
    {e : ℕ} : ∀ x : ↥(Braid.PureBraidGroup n), x ∈ Subgroup.lowerCentralSeries ⊤ e →
      ∃ y : ↥(Braid.PureBraidGroup N), y ∈ Subgroup.lowerCentralSeries ⊤ e ∧
        Passes c d x.1 y.1 := by
  induction e with
  | zero =>
    intro x _
    obtain ⟨y, hy, h'⟩ := h n N hn hN x.1 x.2
    exact ⟨⟨y, hy⟩, Subgroup.mem_top _, h'⟩
  | succ e ih =>
    intro x hx
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨p, hp, q, -, rfl⟩ := hx
      obtain ⟨p', hp', h₁⟩ := ih p hp
      obtain ⟨q', hq', h₂⟩ := h n N hn hN q.1 q.2
      exact ⟨⁅p', ⟨q', hq'⟩⁆, Subgroup.commutator_mem_commutator hp' (Subgroup.mem_top _),
        ((h₁.mul h₂).mul h₁.inv).mul h₂.inv⟩
    | one => exact ⟨1, one_mem _, Passes.one c d hn hN⟩
    | mul x y _ _ hx hy =>
      obtain ⟨x', hx', h₁⟩ := hx
      obtain ⟨y', hy', h₂⟩ := hy
      exact ⟨x' * y', mul_mem hx' hy', h₁.mul h₂⟩
    | inv x _ hx =>
      obtain ⟨x', hx', h₁⟩ := hx
      exact ⟨x'⁻¹, inv_mem hx', h₁.inv⟩

end Lifts

/-- The word of a band of `m` strands going up. -/
abbrev upWord (m : ℕ) : FT := of (List.replicate m true)

variable {m : ℕ}

section BandBraid

variable {K : ℕ}

/-- The pure braid `x` on `2K + 1` bands of `m` strands, drawn on the zigzag of a band. -/
noncomputable def bandBraid (m K : ℕ) (x : ↥(Braid.PureBraidGroup ((2 * K + 1) * m))) :
    zigzagObj (upWord m) (upWord m)ᘁ K ⟶ zigzagObj (upWord m) (upWord m)ᘁ K :=
  colouredBraid (shortCircuitWord m K) (length_shortCircuitWord m K) x

/-- The trivial braid is the identity. -/
theorem bandBraid_one : bandBraid m K 1 = 𝟙 _ :=
  colouredBraid_one _ _

/-- In a product of braids the left factor is on top. -/
theorem bandBraid_mul (x y : ↥(Braid.PureBraidGroup ((2 * K + 1) * m))) :
    bandBraid m K (x * y) = bandBraid m K y ≫ bandBraid m K x :=
  colouredBraid_mul _ _ x y

/-- Straight strands beside a braid. -/
theorem bandBraid_stabilizationLE (x : ↥(Braid.PureBraidGroup ((2 * K + 1) * m))) (j : ℕ) :
    bandBraid m (K + j) (Braid.PureBraidGroup.stabilizationLE m (Nat.le_add_right K j) x) =
      zigzagStab (upWord m) (upWord m)ᘁ (bandBraid m K x) j :=
  colouredBraid_stabilizationLE_add m K x j

/-- The closure of a stable pure braid. -/
theorem framedStableShortCircuitClosure_of (x : ↥(Braid.PureBraidGroup ((2 * K + 1) * m))) :
    framedStableShortCircuitClosure m (Braid.StablePureBraidGroup.of m K x) =
      zigzagCups (upWord m) (upWord m)ᘁ K ≫ bandBraid m K x ≫
        zigzagCaps (upWord m) (upWord m)ᘁ K :=
  rfl

/-- A cable between the zigzags with `K` and with `K + 1` bends lets the elements of each term of
the lower central series pass. -/
theorem Cables.exists_bandBraid {c : zigzagObj (upWord m) (upWord m)ᘁ K ⟶
      zigzagObj (upWord m) (upWord m)ᘁ (K + 1)}
    {d : zigzagObj (upWord m) (upWord m)ᘁ (K + 1) ⟶ zigzagObj (upWord m) (upWord m)ᘁ K}
    (h : Cables c d) {e : ℕ} {x : ↥(Braid.PureBraidGroup ((2 * K + 1) * m))}
    (hx : x ∈ Subgroup.lowerCentralSeries ⊤ e) :
    ∃ y : ↥(Braid.PureBraidGroup ((2 * (K + 1) + 1) * m)), y ∈ Subgroup.lowerCentralSeries ⊤ e ∧
      c ≫ bandBraid m (K + 1) y = bandBraid m K x ≫ c ∧
        bandBraid m (K + 1) y ≫ d = d ≫ bandBraid m K x := by
  have hK := length_shortCircuitWord m K
  have hK' := length_shortCircuitWord m (K + 1)
  obtain ⟨y, hy, f, g, hf, hg, h₁, h₂⟩ := h.lifts.exists_mem_lowerCentralSeries hK hK' x hx
  obtain rfl := hf.unique (draws_colouredBraid _ hK x)
  obtain rfl := hg.unique (draws_colouredBraid _ hK' y)
  exact ⟨y, hy, h₁, h₂⟩

/-- A braid with one more bend of straight strands can be moved past the last upper arc. -/
theorem bandBraid_stabilization_comp_capAt (x : ↥(Braid.PureBraidGroup ((2 * K + 1) * m))) :
    bandBraid m (K + 1) (Braid.PureBraidGroup.stabilization m K x) ≫
        capAt (upWord m) (upWord m)ᘁ K K =
      capAt (upWord m) (upWord m)ᘁ K K ≫ bandBraid m K x := by
  have h := colouredBraid_stabilization m K (shortCircuitWord m K) _
    (length_shortCircuitWord m K) (length_shortCircuitWord m (K + 1)) x
  rw [capAt_self]
  refine (congrArg (fun f => f ≫ zigzagUnbend (upWord m) (upWord m)ᘁ K) h).trans ?_
  exact whiskerRight_comp_zigzagUnbend _ _ K _

end BandBraid

/-- The stable pure braid `t` can be put on top of every stable pure braid without changing its
closure. -/
def IsTop (t : Braid.StablePureBraidGroup m) : Prop :=
  ∀ z, framedStableShortCircuitClosure m (t * z) = framedStableShortCircuitClosure m z

/-- The stable pure braid `b` can be put below every stable pure braid without changing its
closure. -/
def IsBottom (b : Braid.StablePureBraidGroup m) : Prop :=
  ∀ z, framedStableShortCircuitClosure m (z * b) = framedStableShortCircuitClosure m z

/-- A pure braid that disappears under the upper arcs of the closure can be put on top. -/
theorem isTop_of {K : ℕ} {t : ↥(Braid.PureBraidGroup ((2 * K + 1) * m))}
    (h : bandBraid m K t ≫ zigzagCaps (upWord m) (upWord m)ᘁ K =
      zigzagCaps (upWord m) (upWord m)ᘁ K) :
    IsTop (Braid.StablePureBraidGroup.of m K t) := by
  intro z
  obtain ⟨l, z, rfl⟩ := Braid.StablePureBraidGroup.exists_of_eq z
  have h' := zigzagStab_comp_zigzagOut h l
  rw [← Braid.StablePureBraidGroup.of_stabilizationLE m (Nat.le_add_right K l) t,
    ← Braid.StablePureBraidGroup.of_stabilizationLE m (Nat.le_add_left l K) z, ← map_mul,
    framedStableShortCircuitClosure_of, framedStableShortCircuitClosure_of, bandBraid_mul,
    bandBraid_stabilizationLE, zigzagCaps_add, Category.assoc, reassoc_of% h']

/-- A pure braid that disappears over the lower arcs of the closure can be put below. -/
theorem isBottom_of {K : ℕ} {b : ↥(Braid.PureBraidGroup ((2 * K + 1) * m))}
    (h : zigzagCups (upWord m) (upWord m)ᘁ K ≫ bandBraid m K b =
      zigzagCups (upWord m) (upWord m)ᘁ K) :
    IsBottom (Braid.StablePureBraidGroup.of m K b) := by
  intro z
  obtain ⟨l, z, rfl⟩ := Braid.StablePureBraidGroup.exists_of_eq z
  have h' := zigzagIns_comp_zigzagStab h l
  rw [← Braid.StablePureBraidGroup.of_stabilizationLE m (Nat.le_add_right K l) b,
    ← Braid.StablePureBraidGroup.of_stabilizationLE m (Nat.le_add_left l K) z, ← map_mul,
    framedStableShortCircuitClosure_of, framedStableShortCircuitClosure_of, bandBraid_mul,
    bandBraid_stabilizationLE, zigzagCups_add, Category.assoc, Category.assoc, Category.assoc,
    reassoc_of% h']

/-- The stable pure braid `z` is `z'` between an element on top and an element below that do not
matter for closures, both in the term `e` of the lower central series. -/
def Slides (e : ℕ) (z z' : Braid.StablePureBraidGroup m) : Prop :=
  ∃ t b, IsTop t ∧ IsBottom b ∧ t ∈ Subgroup.lowerCentralSeries ⊤ e ∧
    b ∈ Subgroup.lowerCentralSeries ⊤ e ∧ z = t * z' * b

/-- Every element slides to itself. -/
theorem Slides.refl (e : ℕ) (z : Braid.StablePureBraidGroup m) : Slides e z z :=
  ⟨1, 1, fun z => by rw [one_mul], fun z => by rw [mul_one], one_mem _, one_mem _,
    by rw [one_mul, mul_one]⟩

/-- Sliding twice is sliding. -/
theorem Slides.trans {e : ℕ} {z z' z'' : Braid.StablePureBraidGroup m} (h : Slides e z z')
    (h' : Slides e z' z'') : Slides e z z'' := by
  obtain ⟨t, b, ht, hb, ht', hb', rfl⟩ := h
  obtain ⟨s, c, hs, hc, hs', hc', rfl⟩ := h'
  refine ⟨t * s, c * b, fun z => ?_, fun z => ?_, mul_mem ht' hs', mul_mem hc' hb', ?_⟩
  · rw [mul_assoc, ht, hs]
  · rw [← mul_assoc, hb, hc]
  · simp only [mul_assoc]

section

variable {K e : ℕ} {y y' : ↥(Braid.PureBraidGroup ((2 * K + 1) * m))}

/-- Pure braids that agree over the lower arcs of the closure slide to each other. -/
theorem slides_of_cups (hy : y ∈ Subgroup.lowerCentralSeries ⊤ e)
    (hy' : y' ∈ Subgroup.lowerCentralSeries ⊤ e)
    (h : zigzagCups (upWord m) (upWord m)ᘁ K ≫ bandBraid m K y =
      zigzagCups (upWord m) (upWord m)ᘁ K ≫ bandBraid m K y') :
    Slides e (Braid.StablePureBraidGroup.of m K y) (Braid.StablePureBraidGroup.of m K y') := by
  refine ⟨1, Braid.StablePureBraidGroup.of m K (y'⁻¹ * y), fun z => by rw [one_mul],
    isBottom_of ?_, one_mem _, Braid.StablePureBraidGroup.map_mem_lowerCentralSeries _
      (mul_mem (inv_mem hy') hy), by rw [map_mul, map_inv, one_mul, mul_inv_cancel_left]⟩
  rw [bandBraid_mul, reassoc_of% h, ← bandBraid_mul, inv_mul_cancel, bandBraid_one,
    Category.comp_id]

/-- Pure braids that agree under the upper arcs of the closure slide to each other. -/
theorem slides_of_caps (hy : y ∈ Subgroup.lowerCentralSeries ⊤ e)
    (hy' : y' ∈ Subgroup.lowerCentralSeries ⊤ e)
    (h : bandBraid m K y ≫ zigzagCaps (upWord m) (upWord m)ᘁ K =
      bandBraid m K y' ≫ zigzagCaps (upWord m) (upWord m)ᘁ K) :
    Slides e (Braid.StablePureBraidGroup.of m K y) (Braid.StablePureBraidGroup.of m K y') := by
  refine ⟨Braid.StablePureBraidGroup.of m K (y * y'⁻¹), 1, isTop_of ?_, fun z => by rw [mul_one],
    Braid.StablePureBraidGroup.map_mem_lowerCentralSeries _ (mul_mem hy (inv_mem hy')),
    one_mem _, by rw [map_mul, map_inv, mul_one, inv_mul_cancel_right]⟩
  rw [bandBraid_mul, Category.assoc, h, ← Category.assoc, ← bandBraid_mul, mul_inv_cancel,
    bandBraid_one, Category.id_comp]

end

/-- A pure braid `x` moved past one more lower arc, in any place, slides to `x`: it is moved on past
the upper arc in the same place, the next lower arc and so on, until it is past the last one. -/
theorem slides_of_cupAt {e k : ℕ} {x : ↥(Braid.PureBraidGroup ((2 * k + 1) * m))}
    (hx : x ∈ Subgroup.lowerCentralSeries ⊤ e) : ∀ (r i : ℕ) (_ : i + r = k)
      (y : ↥(Braid.PureBraidGroup ((2 * (k + 1) + 1) * m))),
      y ∈ Subgroup.lowerCentralSeries ⊤ e →
      cupAt (upWord m) (upWord m)ᘁ k i ≫ bandBraid m (k + 1) y =
        bandBraid m k x ≫ cupAt (upWord m) (upWord m)ᘁ k i →
      Slides e (Braid.StablePureBraidGroup.of m (k + 1) y)
        (Braid.StablePureBraidGroup.of m k x) := by
  -- an element that shares the cup with `y` and the cap of the same place with the next element
  have step : ∀ (i : ℕ) (y : ↥(Braid.PureBraidGroup ((2 * (k + 1) + 1) * m))),
      y ∈ Subgroup.lowerCentralSeries ⊤ e →
      cupAt (upWord m) (upWord m)ᘁ k i ≫ bandBraid m (k + 1) y =
        bandBraid m k x ≫ cupAt (upWord m) (upWord m)ᘁ k i →
      ∀ z : ↥(Braid.PureBraidGroup ((2 * (k + 1) + 1) * m)),
        z ∈ Subgroup.lowerCentralSeries ⊤ e →
        bandBraid m (k + 1) z ≫ capAt (upWord m) (upWord m)ᘁ k i =
          capAt (upWord m) (upWord m)ᘁ k i ≫ bandBraid m k x →
        Slides e (Braid.StablePureBraidGroup.of m (k + 1) y)
          (Braid.StablePureBraidGroup.of m (k + 1) z) := by
    intro i y hy h z hz h'
    obtain ⟨y', hy', h₁, h₂⟩ := (cables_cupAt (List.replicate m true) i k).exists_bandBraid hx
    refine (slides_of_cups hy hy' ?_).trans (slides_of_caps hy' hz ?_)
    · rw [zigzagCups_comp_cupAt _ _ i, Category.assoc, Category.assoc, h, h₁]
    · rw [capAt_comp_zigzagCaps _ _ i, ← Category.assoc, ← Category.assoc, h₂, h']
  intro r
  induction r with
  | zero =>
    intro i hi y hy h
    obtain rfl : i = k := hi
    have h1 := step i y hy h (Braid.PureBraidGroup.stabilization m i x)
      (Braid.StablePureBraidGroup.map_mem_lowerCentralSeries _ hx)
      (bandBraid_stabilization_comp_capAt x)
    rwa [Braid.StablePureBraidGroup.of_stabilization] at h1
  | succ r ih =>
    intro i hi y hy h
    obtain ⟨z, hz, h₁, h₂⟩ := (cables_cupAt_succ (List.replicate m true) (i := i) (k := k)
      (by omega)).exists_bandBraid hx
    exact (step i y hy h z hz h₂).trans (ih (i + 1) (by omega) z hz h₁)

/-- A pure braid in a term of the lower central series can be moved past `K` bends on its first
band: it becomes an element of the same term that slides to it. -/
theorem exists_slides_zigzagIns {e j : ℕ} {y : ↥(Braid.PureBraidGroup ((2 * j + 1) * m))}
    (hy : y ∈ Subgroup.lowerCentralSeries ⊤ e) : ∀ (K M : ℕ) (hM : K + j = M),
      ∃ s : ↥(Braid.PureBraidGroup ((2 * M + 1) * m)), s ∈ Subgroup.lowerCentralSeries ⊤ e ∧
        bandBraid m j y ≫ zigzagIns (upWord m) (upWord m)ᘁ K j ≫
            eqToHom (congrArg (zigzagObj (upWord m) (upWord m)ᘁ) hM) =
          (zigzagIns (upWord m) (upWord m)ᘁ K j ≫
            eqToHom (congrArg (zigzagObj (upWord m) (upWord m)ᘁ) hM)) ≫ bandBraid m M s ∧
        Slides e (Braid.StablePureBraidGroup.of m M s) (Braid.StablePureBraidGroup.of m j y)
  | 0, M, hM => by
    obtain rfl : j = M := by omega
    refine ⟨y, hy, ?_, .refl _ _⟩
    rw [zigzagIns_zero _ _ j (by rw [Nat.zero_add]), eqToHom_trans, eqToHom_refl,
      Category.comp_id, Category.id_comp]
  | K + 1, M, hM => by
    obtain rfl : K + j + 1 = M := by omega
    obtain ⟨s, hs, h₁, h₂⟩ := exists_slides_zigzagIns hy K (K + j) rfl
    obtain ⟨t, ht, h₃, -⟩ :=
      (cables_cupAt (List.replicate m true) 0 (K + j)).exists_bandBraid hs
    refine ⟨t, ht, ?_, (slides_of_cupAt hs (K + j) 0 (Nat.zero_add _) t ht h₃).trans h₂⟩
    rw [eqToHom_refl, Category.comp_id] at h₁
    rw [zigzagIns_succ _ _ K j (congrArg _ hM.symm), Category.assoc, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id, reassoc_of% h₁, Category.assoc, h₃]

/-- The closure of an element `z` of a term of the lower central series of the stable pure braid
group, on top of the closure of its inverse, is the closure of an element of the next term. -/
theorem exists_framedStableShortCircuitClosure_inv_comp {e : ℕ} {z : Braid.StablePureBraidGroup m}
    (hz : z ∈ Subgroup.lowerCentralSeries ⊤ e) :
    ∃ u : Braid.StablePureBraidGroup m, u ∈ Subgroup.lowerCentralSeries ⊤ (e + 1) ∧
      framedStableShortCircuitClosure m z⁻¹ ≫ framedStableShortCircuitClosure m z =
        framedStableShortCircuitClosure m u := by
  obtain ⟨k, x, hx, rfl⟩ := Braid.StablePureBraidGroup.exists_mem_lowerCentralSeries_of_eq z hz
  obtain ⟨s, hs, h₁, t, b, ht, hb, ht', hb', h₂⟩ :=
    exists_slides_zigzagIns (inv_mem hx) k (k + k) rfl
  have h₃ : framedStableShortCircuitClosure m (Braid.StablePureBraidGroup.of m k x)⁻¹ ≫
      framedStableShortCircuitClosure m (Braid.StablePureBraidGroup.of m k x) =
      framedStableShortCircuitClosure m (Braid.StablePureBraidGroup.of m k x *
        Braid.StablePureBraidGroup.of m (k + k) s) := by
    rw [eqToHom_refl, Category.comp_id] at h₁
    rw [← map_inv, framedStableShortCircuitClosure_of, framedStableShortCircuitClosure_of,
      zigzag_closure_comp_closure _ _ _ _ _ h₁, ← bandBraid_stabilizationLE, ← bandBraid_mul,
      ← framedStableShortCircuitClosure_of, map_mul, Braid.StablePureBraidGroup.of_stabilizationLE]
  refine ⟨⁅t⁻¹, Braid.StablePureBraidGroup.of m k x⁆, Subgroup.commutator_mem_commutator
    (inv_mem ht') (Subgroup.mem_top _), ?_⟩
  have key : ∀ {G : Type} [Group G] (t z : G), z * (t * z⁻¹) = t * ⁅t⁻¹, z⁆ := fun t z => by
    rw [commutatorElement_def, inv_inv, mul_assoc, mul_assoc, mul_inv_cancel_left]
  rw [h₃, h₂, ← mul_assoc, hb, map_inv, key, ht]

/-- The closure of an element of the term `e` of the lower central series has an inverse under
stacking up to γ_{n+1}-equivalence. -/
theorem exists_comp_eqvGen_id_of_mem {n : ℕ} : ∀ (r e : ℕ) (_ : e + r = n)
    (z : Braid.StablePureBraidGroup m), z ∈ Subgroup.lowerCentralSeries ⊤ e →
      ∃ L ∈ Set.range (framedStableShortCircuitClosure m), Relation.EqvGen
        (IsGammaEquivalent m (n + 1)) (L ≫ framedStableShortCircuitClosure m z) (𝟙 (upWord m))
  | 0, e, he, z, hz => by
    obtain rfl : e = n := he
    refine ⟨𝟙 _, ⟨1, framedStableShortCircuitClosure_one m⟩, .rel _ _ ⟨0, 0, z, 1, ?_, ?_, ?_⟩⟩
    · rw [strandTwists_zero, Category.comp_id, Category.id_comp]
    · rw [strandTwists_zero, Category.comp_id, framedStableShortCircuitClosure_one]
    · rwa [inv_one, mul_one]
  | r + 1, e, he, z, hz => by
    obtain ⟨u, hu, h⟩ := exists_framedStableShortCircuitClosure_inv_comp hz
    obtain ⟨L, hL, h'⟩ := exists_comp_eqvGen_id_of_mem (n := n) r (e + 1) (by omega) u hu
    refine ⟨L ≫ framedStableShortCircuitClosure m z⁻¹,
      comp_mem_range_framedStableShortCircuitClosure hL ⟨_, rfl⟩, ?_⟩
    rwa [Category.assoc, h]

/-- **Goussarov–Habiro.** Every string link has an inverse under stacking up to
γ_{n+1}-equivalence. -/
theorem exists_comp_eqvGen_id (n : ℕ) {L : upWord m ⟶ upWord m}
    (hL : L ∈ Set.range (framedStableShortCircuitClosure m)) :
    ∃ L' ∈ Set.range (framedStableShortCircuitClosure m),
      Relation.EqvGen (IsGammaEquivalent m (n + 1)) (L' ≫ L) (𝟙 (upWord m)) := by
  obtain ⟨z, rfl⟩ := hL
  exact exists_comp_eqvGen_id_of_mem n 0 (Nat.zero_add n) z (Subgroup.mem_top z)

end TangleB.FT
