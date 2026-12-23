/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConfigurationCoordinates
import Canon.Lemmas.OblomkovRozansky.GeneratorLoci
import Canon.Lemmas.OblomkovRozansky.GeneratorSequences
import Canon.Lemmas.OblomkovRozansky.KoszulAugmentation
import Canon.Lemmas.OblomkovRozansky.LinearVanishing
import Canon.Lemmas.OblomkovRozansky.SectionRetraction

/-!
# The equations of the generators cut out their loci

In the coordinates `X̃ = g₁⁻¹ X g₁`, `g₁`, `u = g₁⁻¹ g₂`, `Y₁`, `Y₂` of `𝒳_2` the equations of the
unit are coordinates and those of a crossing are coordinates but one, which is linear in the
entries of `X̃`. Hence they are weakly regular in the regular functions and generate the ideal of
their common zeros.

## Main results

* `OblomkovRozansky.exists_isInvariantPresentation_unitRow`,
  `OblomkovRozansky.exists_isInvariantPresentation_crossingRow`.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial

namespace OblomkovRozansky

attribute [local instance] coordinateAlgebra

variable {n : ℕ}

/-- The point whose coordinates are `X̃`, `g₁`, `u` and the `Y_k`. -/
def straighten (z : ConfigPoint n 2) : ConfigPoint n 2 where
  X := framedX z
  g := ![z.g 0, (z.g 0)⁻¹ * z.g 1]
  Y := z.Y
  Y_strict := z.Y_strict

/-- The point with given `X̃`, `g₁`, `u` and `Y_k`. -/
def unstraighten (z : ConfigPoint n 2) : ConfigPoint n 2 where
  X := (z.g 0).val * z.X * ((z.g 0)⁻¹).val
  g := ![z.g 0, z.g 0 * z.g 1]
  Y := z.Y
  Y_strict := z.Y_strict

theorem unstraighten_straighten (z : ConfigPoint n 2) : unstraighten (straighten z) = z := by
  ext1
  · simp [unstraighten, straighten, framedX, Matrix.mul_assoc]
  · funext k
    rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl <;> simp [unstraighten, straighten]
  · rfl

theorem straighten_unstraighten (z : ConfigPoint n 2) : straighten (unstraighten z) = z := by
  ext1
  · simp [unstraighten, straighten, framedX, Matrix.mul_assoc]
  · funext k
    rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl <;> simp [unstraighten, straighten]
  · rfl

/-- Regular functions pull back along a map of points with regular coordinates. -/
theorem comp_mem_configRing {φ : ConfigPoint n 2 → ConfigPoint n 2}
    (hX : ∀ i j, (fun z => (φ z).X i j) ∈ configRing n 2)
    (hg : ∀ k i j, (fun z => ((φ z).g k).val i j) ∈ configRing n 2)
    (hdet : ∀ k, (fun z => (((φ z).g k).val.det)⁻¹) ∈ configRing n 2)
    (hY : ∀ k i j, (fun z => (φ z).Y k i j) ∈ configRing n 2)
    {a : ConfigPoint n 2 → ℂ} (ha : a ∈ configRing n 2) :
    (fun z => a (φ z)) ∈ configRing n 2 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
    · exact hX q.1 q.2
    · exact hg q.1 q.2.1 q.2.2
    · exact hdet k
    · exact hY q.1 q.2.1 q.2.2
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem comp_straighten_mem {a : ConfigPoint n 2 → ℂ} (ha : a ∈ configRing n 2) :
    (fun z => a (straighten z)) ∈ configRing n 2 := by
  refine comp_mem_configRing (φ := straighten) (fun i j => (framedX_mem i j).1)
    (fun k => ?_) (fun k => ?_)
    (fun k i j => Y_mem_configRing k i j) ha <;> rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl
  · exact g_mem_configRing 0
  · exact fun i j => (transition_mem i j).1
  · exact detInv_mem_configRing 0
  · convert mul_mem (matrixDet_mem (g_mem_configRing (n := n) (ℓ := 2) 0))
      (detInv_mem_configRing 1) using 1
    funext z
    simp [straighten, Matrix.coe_units_inv, Matrix.det_nonsing_inv, mul_comm]

theorem comp_unstraighten_mem {a : ConfigPoint n 2 → ℂ} (ha : a ∈ configRing n 2) :
    (fun z => a (unstraighten z)) ∈ configRing n 2 := by
  refine comp_mem_configRing (φ := unstraighten)
    (matrixMul_mem (matrixMul_mem (g_mem_configRing 0) X_mem_configRing)
    (gInv_mem_configRing 0)) (fun k => ?_) (fun k => ?_)
    (fun k i j => Y_mem_configRing k i j) ha <;>
    rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl
  · exact g_mem_configRing 0
  · simpa [unstraighten] using
      matrixMul_mem (g_mem_configRing (n := n) (ℓ := 2) 0) (g_mem_configRing 1)
  · exact detInv_mem_configRing 0
  · convert mul_mem (detInv_mem_configRing (n := n) (ℓ := 2) 0) (detInv_mem_configRing 1) using 1
    funext z
    simp [unstraighten, mul_comm]

/-- The change to the coordinates `X̃`, `g₁`, `u`, `Y_k`, on regular functions. -/
def straightenEquiv (n : ℕ) : configRing n 2 ≃ₐ[ℂ] configRing n 2 where
  toFun a := ⟨fun z => a.1 (straighten z), comp_straighten_mem a.2⟩
  invFun a := ⟨fun z => a.1 (unstraighten z), comp_unstraighten_mem a.2⟩
  left_inv a := Subtype.ext (funext fun z => congrArg a.1 (straighten_unstraighten z))
  right_inv a := Subtype.ext (funext fun z => congrArg a.1 (unstraighten_straighten z))
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem straightenEquiv_apply (a : configRing n 2) (z : ConfigPoint n 2) :
    (straightenEquiv n a).1 z = a.1 (straighten z) :=
  rfl

/-- Invariant functions that are polynomials in the straightened coordinates, are weakly regular
and whose polynomials generate, up to powers of the determinants, the ideal of their zeros,
present their zero locus. -/
theorem isInvariantPresentation_of_coordinates
    {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    {row : Root n 2 → (configurationSpace n 2).leftInvariants}
    (E : Root n 2 → MvPolynomial (ConfigVar n 2) ℂ)
    (hE : ∀ a z, eval (fun v => coordValue v (straighten z)) (E a) = (row a).1 z)
    (hZ : ∀ z, z ∈ Z ↔ ∀ a, (row a).1 z = 0)
    {l : List (Root n 2)} (hl : l.Nodup) (hmem : ∀ a, a ∈ l)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (configRing n 2)
      ((l.map E).map (algebraMap (MvPolynomial (ConfigVar n 2) ℂ) (configRing n 2))))
    (hspan : ∀ p, (∀ x, (∀ a, eval x (E a) = 0) → eval x (detProduct n 2) ≠ 0 → eval x p = 0) →
      ∃ m, detProduct n 2 ^ m * p ∈ Ideal.span (Set.range E)) :
    IsInvariantPresentation (configurationSpace n 2) Z row l (coordinateSection 0).retraction := by
  let rowR : Root n 2 → configRing n 2 := fun a => ⟨(row a).1, (row a).2.1⟩
  have hrow : ∀ a, straightenEquiv n (coordinateHom n 2 (E a)) = rowR a := fun a =>
    Subtype.ext (funext fun z => by
      rw [straightenEquiv_apply, coordinateHom_apply]
      exact hE a z)
  refine ⟨hl, hmem, fun a h => (coordinateSection 0).retraction_of_mem a h, ?_,
    fun a z hz => (hZ z).1 hz a, ?_⟩
  · show RingTheory.Sequence.IsWeaklyRegular (configRing n 2) (l.map rowR)
    refine ((straightenEquiv n).toRingEquiv.toAddEquiv.isWeaklyRegular_congr ?_).1 hreg
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro b _ x
    show straightenEquiv n (coordinateHom n 2 (E b) * x) = rowR b * straightenEquiv n x
    rw [map_mul, hrow]
  · suffices H : ∀ a : configRing n 2, (∀ z ∈ Z, a.1 z = 0) →
        a ∈ Ideal.ofList (l.map rowR) • (⊤ : Submodule (configRing n 2) (configRing n 2)) from
      fun a ha _ => H a ha
    intro a ha
    rw [smul_eq_mul, Ideal.mul_top]
    have : IsLocalization.Away (detProduct n 2) (configRing n 2) := isLocalization_configRing n 2
    have hunit : IsUnit (coordinateHom n 2 (detProduct n 2)) :=
      IsLocalization.Away.algebraMap_isUnit (S := configRing n 2) (detProduct n 2)
    let a' : configRing n 2 := (straightenEquiv n).symm a
    obtain ⟨k, p, hp⟩ := exists_mul_detProduct_pow a'
    obtain ⟨m, hm⟩ := hspan p fun x hx hD => by
      obtain ⟨z, rfl⟩ := exists_point_of_eval_ne_zero hD
      have hz : unstraighten z ∈ Z := (hZ _).2 fun b => by
        rw [← hE, straighten_unstraighten]
        exact hx b
      have h := congrArg (fun f : configRing n 2 => f.1 z) hp
      rw [← coordinateHom_apply, ← h]
      show (a : configRing n 2).1 (unstraighten z) * _ = 0
      rw [ha _ hz, zero_mul]
    have hmap : ∀ q ∈ Ideal.span (Set.range E),
        straightenEquiv n (coordinateHom n 2 q) ∈ Ideal.ofList (l.map rowR) := fun q hq => by
      induction hq using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨b, rfl⟩ := hq
        rw [hrow]
        exact Ideal.subset_span (List.mem_map.2 ⟨b, hmem b, rfl⟩)
      | zero => simp
      | add q q' _ _ hq hq' => simpa using add_mem hq hq'
      | smul c q _ hq => simpa using Ideal.mul_mem_left _ _ hq
    have h := hmap _ hm
    rw [map_mul, map_pow, ← hp, map_mul, map_pow, map_mul, map_pow,
      show straightenEquiv n a' = a from AlgEquiv.apply_symm_apply _ _] at h
    have hu : IsUnit (straightenEquiv n (coordinateHom n 2 (detProduct n 2))) :=
      hunit.map (straightenEquiv n).toRingEquiv.toRingHom
    rw [mul_comm, mul_assoc, ← pow_add] at h
    exact (Ideal.mul_unit_mem_iff_mem _ (hu.pow _)).1 h

/-- The coordinate below the diagonal of `X̃` or `u` of a root. -/
def rootVar (a : Root n 2) : ConfigVar n 2 :=
  if a.copy = 0 then .inl (a.col, a.row) else .inr (.inl (1, a.col, a.row))

theorem rootVar_injective : Function.Injective (rootVar (n := n)) := fun a b h => by
  unfold rootVar at h
  rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.1 ⟨b.copy, rfl⟩ with hb | hb <;>
    simp [ha, hb] at h <;> exact Root.ext (ha.trans hb.symm) h.2 h.1

theorem eval_rootVar (a : Root n 2) (z : (configurationSpace n 2).Point) :
    coordValue (rootVar a) (straighten z) = unitRow a z := by
  rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with ha | ha <;>
    simp [rootVar, unitRow, ha, coordValue, straighten, transition]

/-- A point where the determinants are one and the coordinates of the roots vanish. -/
theorem killVars_detProduct_ne_zero {K : Set (ConfigVar n 2)} (hK : K ⊆ Set.range rootVar) :
    killVars K (detProduct n 2) ≠ 0 := fun h => by
  let z : ConfigPoint n 2 := ⟨0, 1, 0, fun _ _ _ _ => rfl⟩
  have h' := congrArg (eval fun v => coordValue v z) h
  rw [eval_killVars_of_eq_zero, ← coordinateHom_apply, coordinateHom_detProduct, map_zero] at h'
  · simp [z] at h'
  · intro v hv
    obtain ⟨a, rfl⟩ := hK hv
    rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with ha | ha <;>
      simp [rootVar, ha, coordValue, z, Matrix.one_apply_ne a.row_lt_col.ne']

/-- The equations of the unit present its locus. -/
theorem exists_isInvariantPresentation_unitRow (n : ℕ) :
    ∃ l, IsInvariantPresentation (configurationSpace n 2) (unitLocus n)
      (fun a => ⟨unitRow a, unitRow_mem a⟩) l
      (coordinateSection 0).retraction := by
  have := isLocalization_configRing n 2
  refine ⟨Finset.univ.toList, isInvariantPresentation_of_coordinates (fun a => X (rootVar a))
    (fun a z => by rw [eval_X]; exact eval_rootVar a z) (fun _ => mem_unitLocus)
    (Finset.nodup_toList _) (fun a => Finset.mem_toList.2 (Finset.mem_univ a))
    (isWeaklyRegular_map_of_pow (D := detProduct n 2) (configRing n 2) _ ?_) fun p hp => ?_⟩
  · have key := exists_pow_mul_mem_of_variables (D := detProduct n 2)
      (L := (Finset.univ : Finset (Root n 2)).toList.map rootVar)
      ((Finset.nodup_toList _).map rootVar_injective) (tail := ([] : List _)) (by simp)
    simpa [List.map_map, Function.comp_def] using key
  · refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, show Set.range (fun a : Root n 2 => (X (rootVar a) : MvPolynomial _ ℂ)) =
      X '' Set.range rootVar by rw [← Set.range_comp]; rfl]
    exact mem_span_of_vanishing (killVars_detProduct_ne_zero subset_rfl) fun x hx =>
      hp x fun a => by rw [eval_X]; exact hx _ ⟨a, rfl⟩

section Crossing

variable (i : Fin (n - 1))

/-- The entries of `u` as variables. -/
abbrev transitionVar (k l : Fin n) : ConfigVar n 2 :=
  .inr (.inl (1, k, l))

/-- The equation of a crossing in the straightened coordinates. -/
def crossingPolynomial : MvPolynomial (ConfigVar n 2) ℂ :=
  X (transitionVar (leftStrand i) (leftStrand i)) *
      (X (.inl (leftStrand i, leftStrand i)) - X (.inl (rightStrand i, rightStrand i))) +
    X (transitionVar (rightStrand i) (leftStrand i)) * X (.inl (leftStrand i, rightStrand i))

theorem notMem_range_rootVar_of_inl {k l : Fin n} (h : k ≤ l) :
    (.inl (k, l) : ConfigVar n 2) ∉ Set.range rootVar := by
  rintro ⟨a, ha⟩
  rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with hc | hc <;> simp [rootVar, hc] at ha
  obtain ⟨rfl, rfl⟩ := ha
  exact absurd a.row_lt_col (not_lt.2 h)

theorem transitionVar_notMem {k l : Fin n}
    (h : k ≤ l ∨ (k, l) = (rightStrand i, leftStrand i)) :
    transitionVar k l ∉ rootVar '' {a : Root n 2 | a ≠ crossingRoot i} := by
  rintro ⟨a, hne, ha⟩
  rcases Fin.exists_fin_two.1 ⟨a.copy, rfl⟩ with hc | hc <;> simp [rootVar, hc] at ha
  obtain ⟨rfl, rfl⟩ := ha
  rcases h with h | h
  · exact absurd a.row_lt_col (not_lt.2 h)
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact hne (Root.ext hc h₂ h₁)

/-- The determinants do not involve the entries of `X̃`. -/
theorem detProduct_mem_freeOf (p : Fin n × Fin n) :
    detProduct n 2 ∈ freeOf ℂ (.inl p : ConfigVar n 2) := by
  refine Subalgebra.prod_mem _ fun k _ => ?_
  rw [Matrix.det_apply']
  exact sum_mem fun s _ => mul_mem (intCast_mem _ _)
    (Subalgebra.prod_mem _ fun j _ => X_mem_freeOf (by simp))

theorem det_transitionVar_dvd : (varMatrix ℂ (transitionVar (n := n))).det ∣ detProduct n 2 :=
  Finset.dvd_prod_of_mem (fun k => (gMatrix k).det) (Finset.mem_univ 1)

/-- The equation of a crossing is linear in two entries of `X̃`. -/
theorem sub_crossingPolynomial_mem_freeOf :
    crossingPolynomial i - X (transitionVar (leftStrand i) (leftStrand i)) *
        X (.inl (leftStrand i, leftStrand i)) ∈ freeOf ℂ (.inl (leftStrand i, leftStrand i)) ∧
      crossingPolynomial i - X (transitionVar (rightStrand i) (leftStrand i)) *
        X (.inl (leftStrand i, rightStrand i)) ∈
          freeOf ℂ (.inl (leftStrand i, rightStrand i)) := by
  have hlr := (leftStrand_lt_rightStrand i).ne
  constructor
  · rw [crossingPolynomial]
    rw [show ∀ a b c d e : MvPolynomial (ConfigVar n 2) ℂ,
      a * (b - c) + d * e - a * b = d * e - a * c from fun a b c d e => by ring]
    exact sub_mem (mul_mem (X_mem_freeOf (by simp)) (X_mem_freeOf (by simp [hlr.symm])))
      (mul_mem (X_mem_freeOf (by simp)) (X_mem_freeOf (by simp [hlr.symm])))
  · rw [crossingPolynomial, add_sub_cancel_right]
    exact mul_mem (X_mem_freeOf (by simp))
      (sub_mem (X_mem_freeOf (by simp [hlr])) (X_mem_freeOf (by simp [hlr.symm])))

/-- The equations of a crossing present its locus. -/
theorem exists_isInvariantPresentation_crossingRow :
    ∃ l, IsInvariantPresentation (configurationSpace n 2) (crossingLocus i)
      (fun a => ⟨crossingRow i a, crossingRow_mem i a⟩) l
      (coordinateSection 0).retraction := by
  classical
  have := isLocalization_configRing n 2
  let L₀ : List (Root n 2) := (Finset.univ.erase (crossingRoot i)).toList
  have hL₀ : ∀ a, a ∈ L₀ ↔ a ≠ crossingRoot i := fun a => by simp [L₀]
  let E : Root n 2 → MvPolynomial (ConfigVar n 2) ℂ := fun a =>
    if a = crossingRoot i then crossingPolynomial i else X (rootVar a)
  have hlr := (leftStrand_lt_rightStrand i).ne
  have hle := (leftStrand_lt_rightStrand i).le
  have hu : (.inl (leftStrand i, leftStrand i) : ConfigVar n 2) ∉ L₀.map rootVar := fun h =>
    notMem_range_rootVar_of_inl le_rfl (let ⟨a, _, e⟩ := List.mem_map.1 h; ⟨a, e⟩)
  have hw : (.inl (leftStrand i, rightStrand i) : ConfigVar n 2) ∉ L₀.map rootVar := fun h =>
    notMem_range_rootVar_of_inl hle (let ⟨a, _, e⟩ := List.mem_map.1 h; ⟨a, e⟩)
  have hbelow : ∀ k l : Fin n, l < k → (k, l) ≠ (rightStrand i, leftStrand i) →
      ∃ a, a ≠ crossingRoot i ∧ rootVar a = transitionVar k l := fun k l h hne => by
    refine ⟨⟨1, l, k, h⟩, fun e => hne ?_, if_neg (by simp)⟩
    obtain ⟨-, e₁, e₂⟩ := Root.ext_iff.1 e
    exact Prod.ext e₂ e₁
  refine ⟨L₀ ++ [crossingRoot i], isInvariantPresentation_of_coordinates E (fun a z => ?_)
    (fun _ => mem_crossingLocus) (List.nodup_append.2 ⟨Finset.nodup_toList _,
      List.nodup_singleton _, fun a ha b hb => by
        rw [List.mem_singleton.1 hb]
        exact (hL₀ a).1 ha⟩)
    (fun a => List.mem_append.2 ((em (a = crossingRoot i)).symm.imp (hL₀ a).2
      List.mem_singleton.2)) ?_ fun p hp => ?_⟩
  · by_cases h : a = crossingRoot i
    · simp [E, h, crossingRow, crossingPolynomial, coordValue, straighten, transition]
    · simp only [E, crossingRow, if_neg h, eval_X]
      exact eval_rootVar a z
  · have key := isWeaklyRegular_crossing (B := ℂ) (transitionVar (n := n)) (configRing n 2)
      det_transitionVar_dvd (i := leftStrand i) (i' := rightStrand i)
      (u := (.inl (leftStrand i, leftStrand i) : ConfigVar n 2))
      (u' := .inl (rightStrand i, rightStrand i)) (w := .inl (leftStrand i, rightStrand i))
      (L := L₀.map rootVar) ((Finset.nodup_toList _).map rootVar_injective) (fun _ => 0)
      (fun _ _ _ _ => zero_mem _)
      (fun k l h hne => ⟨by
        obtain ⟨a, ha, e⟩ := hbelow k l h hne
        exact List.mem_map.2 ⟨a, (hL₀ a).2 ha, e⟩, rfl⟩)
      hu hw (by simp [hlr.symm]) (by simp [hlr.symm]) (by simp [hlr.symm]) (by simp) (by simp)
    have e : (L₀ ++ [crossingRoot i]).map E = (L₀.map rootVar).map X ++ [crossingPolynomial i] := by
      rw [List.map_append, List.map_map]
      simp only [List.map_cons, List.map_nil, E, if_true]
      exact congrArg (· ++ _) (List.map_congr_left fun a ha => if_neg ((hL₀ a).1 ha))
    rw [e]
    simpa [crossingPolynomial] using key
  · obtain ⟨m, hm⟩ := exists_pow_mul_mem_of_vanishing_family (D := detProduct n 2) (p := p)
      (K := rootVar '' {a : Root n 2 | a ≠ crossingRoot i}) (g := crossingPolynomial i)
      ![(.inl (leftStrand i, leftStrand i) : ConfigVar n 2), .inl (leftStrand i, rightStrand i)]
      ![X (transitionVar (leftStrand i) (leftStrand i)),
        X (transitionVar (rightStrand i) (leftStrand i))]
      (Fin.forall_fin_two.2 ⟨X_mem_freeOf (by simp), X_mem_freeOf (by simp)⟩)
      (Fin.forall_fin_two.2 (sub_crossingPolynomial_mem_freeOf i)) (Fin.forall_fin_two.2
        ⟨detProduct_mem_freeOf _, detProduct_mem_freeOf _⟩)
      (Fin.forall_fin_two.2 ⟨fun ⟨a, _, e⟩ => notMem_range_rootVar_of_inl le_rfl ⟨a, e⟩,
        fun ⟨a, _, e⟩ => notMem_range_rootVar_of_inl hle ⟨a, e⟩⟩)
      (Fin.forall_fin_two.2 ⟨killVars_X_of_notMem (transitionVar_notMem i (Or.inl le_rfl)),
        killVars_X_of_notMem (transitionVar_notMem i (Or.inr rfl))⟩)
      (Fin.forall_fin_two.2 ⟨X_ne_zero _, X_ne_zero _⟩)
      (killVars_detProduct_ne_zero (Set.image_subset_range _ _))
      (Ideal.le_radical (Ideal.mem_of_dvd _ det_transitionVar_dvd
        (det_varMatrix_mem transitionVar (fun k l h hne => Ideal.mem_sup_left (Ideal.subset_span
          (let ⟨a, ha, e⟩ := hbelow k l h hne; ⟨rootVar a, ⟨a, ha, rfl⟩, by rw [e]⟩)))
          (Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩))
          (Ideal.mem_sup_right (Ideal.subset_span ⟨1, rfl⟩)))))
      (fun x hK hD hg => hp x (fun a => by
        by_cases h : a = crossingRoot i
        · simpa [E, h] using hg
        · simpa [E, h] using hK _ ⟨a, h, rfl⟩) hD)
    refine ⟨m, Ideal.span_mono ?_ hm⟩
    rintro _ (⟨_, ⟨a, ha, rfl⟩, rfl⟩ | rfl)
    · exact ⟨a, if_neg ha⟩
    · exact ⟨crossingRoot i, if_pos rfl⟩

end Crossing

end OblomkovRozansky
