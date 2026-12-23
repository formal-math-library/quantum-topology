import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Slice
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AmbientIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.PairBasic
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Stabilisation.Frame

/-!
# The intersection number after a stabilisation

An ambient isotopy acts in the next genus on the old generators alone. The meetings are then the
old ones with the new generator at `1`; each sign changes by `(-1) ^ (g + 1)` and the determinant of
homology by `(-1) ^ g`, so the intersection number is negated.

## Main results

* `Canon.CassonHeegaard.IsAmbientIsotopy.stabilise`
* `Canon.CassonHeegaard.HasIntersectionNumber.stabilise`
-/

noncomputable section

open Matrix Set Function
open scoped ContDiff commutatorElement

namespace Canon.CassonHeegaard

open CharacterVariety (toCoords_ofCoords)

variable {g : ℕ}

/-! ### Tuples with one more handle -/

theorem addHandle_comp_oldSlot {α : Type*} (x : Fin (g + 1) × Fin 2 → α) :
    addHandle (fun j => x (oldSlot j)) (fun s => x (Fin.last g, s)) = x := by
  funext ⟨i, s⟩
  induction i using Fin.lastCases <;> simp [oldSlot]

theorem addHandle_oldSlot {α : Type*} (y : Fin g × Fin 2 → α) (a : Fin 2 → α) (j : Fin g × Fin 2) :
    addHandle y a (oldSlot j) = y j := by
  simp [oldSlot]

theorem conjugate_addHandle (k : SUTwoGroup) (y : SUTwoTuple (Fin g × Fin 2))
    (a : Fin 2 → SUTwoGroup) :
    conjugate k (addHandle y a) = addHandle (conjugate k y) fun s => k * a s * k⁻¹ := by
  funext ⟨i, s⟩
  induction i using Fin.lastCases <;> simp [conjugate]

theorem entries_addHandle (y : SUTwoTuple (Fin g × Fin 2)) (a : Fin 2 → SUTwoGroup) :
    entries (addHandle y a) =
      addHandle (entries y) fun s r c => (a s : Matrix (Fin 2) (Fin 2) ℂ) r c := by
  funext ⟨i, s⟩
  induction i using Fin.lastCases <;> (funext r c; simp [entries])

/-- The relator in genus `g + 1` is the old one times the commutator of the new pair. -/
theorem relatorValue_succ (x : SUTwoTuple (Fin (g + 1) × Fin 2)) :
    relatorValue x =
      relatorValue (fun j => x (oldSlot j)) * ⁅x (Fin.last g, 0), x (Fin.last g, 1)⁆ := by
  rw [relatorValue, orientableWord_succ_last, map_mul, map_commutatorElement,
    FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  congr 1
  exact DFunLike.congr_fun (FreeGroup.ext_hom
    ((FreeGroup.lift x).comp (FreeGroup.map fun j : Fin g × Fin 2 => (j.1.castSucc, j.2)))
    (FreeGroup.lift fun j => x (oldSlot j)) fun j => by simp [oldSlot]) _

theorem relatorValue_addHandle (y : SUTwoTuple (Fin g × Fin 2)) (a : Fin 2 → SUTwoGroup) :
    relatorValue (addHandle y a) = relatorValue y * ⁅a 0, a 1⁆ := by
  rw [relatorValue_succ]
  simp [addHandle_oldSlot]

/-- A tuple with a member `1` put last is irreducible with the tuple. -/
theorem isIrreducibleTuple_snoc_one (u : SUTwoTuple (Fin g)) :
    IsIrreducibleTuple (Fin.snoc (α := fun _ => SUTwoGroup) u 1) ↔ IsIrreducibleTuple u := by
  rw [isIrreducibleTuple_iff, isIrreducibleTuple_iff]
  constructor
  · rintro ⟨i, j, h⟩
    induction i using Fin.lastCases with
    | last => exact absurd (by simp) h
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact absurd (by simp) h
      | cast j => exact ⟨i, j, by simpa using h⟩
  · rintro ⟨i, j, h⟩
    exact ⟨i.castSucc, j.castSucc, by simpa using h⟩

theorem conjugate_snoc_one (k : SUTwoGroup) (u : SUTwoTuple (Fin g)) :
    conjugate k (Fin.snoc (α := fun _ => SUTwoGroup) u 1) =
      Fin.snoc (α := fun _ => SUTwoGroup) (conjugate k u) 1 := by
  funext i
  induction i using Fin.lastCases <;> simp [conjugate]

/-! ### The isotopy -/

/-- An isotopy acting in the next genus on the old generators alone. -/
def stabiliseIsotopy (Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)) (t : ℝ)
    (x : SUTwoTuple (Fin (g + 1) × Fin 2)) : SUTwoTuple (Fin (g + 1) × Fin 2) :=
  addHandle (Φ t fun j => x (oldSlot j)) fun s => x (Fin.last g, s)

variable {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}

/-- An ambient isotopy acting in the next genus is one. -/
theorem IsAmbientIsotopy.stabilise (hΦ : IsAmbientIsotopy Φ) :
    IsAmbientIsotopy (stabiliseIsotopy Φ) where
  smooth := by
    obtain ⟨F, G, hF, hG, hFG⟩ := hΦ.smooth
    let lift : (ℝ → (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) → Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) →
        ℝ → (Fin (g + 1) × Fin 2 → Fin 2 → Fin 2 → ℂ) →
          Fin (g + 1) × Fin 2 → Fin 2 → Fin 2 → ℂ :=
      fun F t e => addHandle (F t fun j => e (oldSlot j)) fun s => e (Fin.last g, s)
    have hlift : ∀ F, ContDiff ℝ ∞ (uncurry F) → ContDiff ℝ ∞ (uncurry (lift F)) := fun F hF => by
      refine contDiff_pi.2 fun ⟨i, s⟩ => ?_
      induction i using Fin.lastCases with
      | last =>
        simp only [uncurry, lift, addHandle_last]
        fun_prop
      | cast i =>
        simp only [uncurry, lift, addHandle_castSucc]
        exact (contDiff_pi.1 (hF.comp (contDiff_fst.prodMk (contDiff_pi.2 fun j =>
          (contDiff_apply ℝ _ (oldSlot j)).comp contDiff_snd))) (i, s))
    refine ⟨lift F, lift G, hlift F hF, hlift G hG, fun t x => ?_⟩
    have h := hFG t fun j => x (oldSlot j)
    constructor
    · rw [stabiliseIsotopy, entries_addHandle, ← h.1]
      rfl
    · rw [stabiliseIsotopy, entries_addHandle]
      simp only [lift, addHandle_oldSlot, addHandle_last]
      rw [show (fun j => entries (Φ t fun i => x (oldSlot i)) j) = entries
        (Φ t fun i => x (oldSlot i))
        from rfl, h.2]
      exact addHandle_comp_oldSlot (entries x)
  bijective t := by
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · rw [← addHandle_comp_oldSlot x, ← addHandle_comp_oldSlot y]
      congr 1
      · exact (hΦ.bijective t).1 (funext fun j => by
          simpa [stabiliseIsotopy, addHandle_oldSlot] using congrFun e (oldSlot j))
      · funext s
        simpa [stabiliseIsotopy] using congrFun e (Fin.last g, s)
    · obtain ⟨z, hz⟩ := (hΦ.bijective t).2 fun j => y (oldSlot j)
      refine ⟨addHandle z fun s => y (Fin.last g, s), ?_⟩
      simp only [stabiliseIsotopy, addHandle_oldSlot, addHandle_last, hz]
      exact addHandle_comp_oldSlot y
  zero x := by rw [stabiliseIsotopy, hΦ.zero, addHandle_comp_oldSlot]
  relatorValue_map t x := by
    rw [stabiliseIsotopy, relatorValue_addHandle, hΦ.relatorValue_map, ← relatorValue_succ]
  map_conjugate t x k := by
    rw [stabiliseIsotopy, stabiliseIsotopy, conjugate_addHandle, ← hΦ.map_conjugate]
    rfl
  compactSupport := by
    obtain ⟨C, hC, hirr, hfix⟩ := hΦ.compactSupport
    have := CharacterVariety.compactSpace_suTwo
    refine ⟨(fun (x : SUTwoTuple (Fin (g + 1) × Fin 2)) j => x (oldSlot j)) ⁻¹' C,
      (hC.isClosed.preimage (continuous_pi fun j => continuous_apply (oldSlot j))).isCompact,
      fun x hx => ?_, fun t x hx => by rw [stabiliseIsotopy, hfix t _ hx, addHandle_comp_oldSlot]⟩
    obtain ⟨i, j, h⟩ := (CassonHeegaard.isIrreducibleTuple_iff _).1 (hirr _ hx)
    exact (CassonHeegaard.isIrreducibleTuple_iff _).2 ⟨_, _, h⟩

/-! ### Differentials -/

/-- A map of tuples with one more generator, which is put in the member `s` of the new pair. -/
def stabiliseMap (f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)) (s : Fin 2)
    (u : SUTwoTuple (Fin (g + 1))) : SUTwoTuple (Fin (g + 1) × Fin 2) :=
  addHandle (f (Fin.init u)) (Pi.mulSingle s (u (Fin.last g)))

theorem stabiliseMap_snoc_one (f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)) (s : Fin 2)
    (u : SUTwoTuple (Fin g)) :
    stabiliseMap f s (Fin.snoc (α := fun _ => SUTwoGroup) u 1) = addHandle (f u) 1 := by
  simp [stabiliseMap]

theorem lift_map_init (u : SUTwoTuple (Fin (g + 1))) (x : FreeGroup (Fin g)) :
    FreeGroup.lift u (FreeGroup.map Fin.castSucc x) = FreeGroup.lift (Fin.init u) x :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift u).comp (FreeGroup.map Fin.castSucc))
    (FreeGroup.lift (Fin.init u)) fun i => by simp [Fin.init]) x

theorem restriction_stabiliseLeft (w : Fin g × Fin 2 → FreeGroup (Fin g)) :
    restriction (stabiliseLeft w) = stabiliseMap (restriction w) 0 := by
  funext u ⟨i, s⟩
  induction i using Fin.lastCases with
  | last => fin_cases s <;> simp [restriction, stabiliseMap]
  | cast i => simp [restriction, stabiliseMap, lift_map_init]

theorem restriction_stabiliseRight (w : Fin g × Fin 2 → FreeGroup (Fin g)) :
    restriction (stabiliseRight w) = stabiliseMap (restriction w) 1 := by
  funext u ⟨i, s⟩
  induction i using Fin.lastCases with
  | last => fin_cases s <;> simp [restriction, stabiliseMap]
  | cast i => simp [restriction, stabiliseMap, lift_map_init]

theorem stabiliseIsotopy_stabiliseMap (t : ℝ)
    (f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)) (s : Fin 2) :
    stabiliseIsotopy Φ t ∘ stabiliseMap f s = stabiliseMap (Φ t ∘ f) s := by
  funext u
  simp [stabiliseIsotopy, stabiliseMap, addHandle_oldSlot]

/-- Velocities are read member by member. -/
theorem velocity_eq_of_forall_apply_eq {ι κ : Type*} {c : ℝ → SUTwoTuple ι}
    {d : ℝ → SUTwoTuple κ} {i : ι} {j : κ} (h : ∀ t, c t i = d t j) (l : Fin 3) :
    velocity c (i, l) = velocity d (j, l) := by
  simp [velocity, h]

/-- A member that stands still has velocity zero. -/
theorem velocity_eq_zero {ι : Type*} {c : ℝ → SUTwoTuple ι} {i : ι} {k : SUTwoGroup}
    (h : ∀ t, c t i = k) (l : Fin 3) : velocity c (i, l) = 0 := by
  rw [velocity_eq_of_forall_apply_eq (d := fun _ (_ : Unit) => k) (j := ()) h l,
    velocity_eq fun _ => hasTangent_const k]
  simp

/-- A member that moves along a one-parameter group has its unit as velocity. -/
theorem velocity_eq_single {ι : Type*} {c : ℝ → SUTwoTuple ι} {i : ι} {l : Fin 3}
    (h : ∀ t, c t i = oneParameter l t) (m : Fin 3) :
    velocity c (i, m) = if m = l then 1 else 0 := by
  rw [velocity_eq_of_forall_apply_eq (d := fun t (_ : Unit) => oneParameter l t) (j := ()) h m,
    velocity_eq fun _ => hasTangent_oneParameter l, oneParameter_zero, suTwoUnit_eq_ofCoords]
  simp [toCoords_ofCoords, Pi.single_apply]

/-- The differential of a stabilised map is block diagonal. -/
theorem differentialMatrix_stabiliseMap
    (f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)) (s : Fin 2) (u : SUTwoTuple (Fin g)) :
    differentialMatrix (stabiliseMap f s) (Fin.snoc (α := fun _ => SUTwoGroup) u 1) =
      stabiliseDifferential (differentialMatrix f u) s := by
  ext ⟨⟨j, t⟩, a⟩ ⟨i, l⟩
  rw [differentialMatrix, Matrix.of_apply]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      by_cases ht : t = s
      · subst ht
        rw [velocity_eq_single (l := l) fun τ => by simp [stabiliseMap]]
        simp [stabiliseDifferential]
      · rw [velocity_eq_zero (k := 1) fun τ => by simp [stabiliseMap, ht]]
        simp [stabiliseDifferential, ht]
    | cast j =>
      rw [velocity_eq_zero (k := f u (j, t)) fun τ => by simp [stabiliseMap]]
      simp [stabiliseDifferential]
  | cast i =>
    have hu : ∀ v : SUTwoGroup, update (Fin.snoc (α := fun _ => SUTwoGroup) u 1) i.castSucc v =
        Fin.snoc (α := fun _ => SUTwoGroup) (update u i v) 1 := fun v =>
      (Fin.snoc_update ..).symm
    induction j using Fin.lastCases with
    | last =>
      rw [velocity_eq_zero (k := 1) fun τ => by simp [stabiliseMap, hu, -Fin.snoc_update]]
      simp [stabiliseDifferential]
    | cast j =>
      rw [velocity_eq_of_forall_apply_eq
        (d := fun τ => f (update u i (u i * oneParameter l τ))) (j := (j, t)) fun τ => by
          simp [stabiliseMap, hu, -Fin.snoc_update]]
      simp [stabiliseDifferential, differentialMatrix]

theorem orbitMatrix_snoc_one (u : SUTwoTuple (Fin g)) :
    orbitMatrix (Fin.snoc (α := fun _ => SUTwoGroup) u 1) = padGenerator (orbitMatrix u) := by
  ext ⟨i, m⟩ l
  induction i using Fin.lastCases <;> simp [padGenerator, orbitMatrix_eq, adMatrix_one]

theorem orbitMatrix_addHandle_one (x : SUTwoTuple (Fin g × Fin 2)) :
    orbitMatrix (addHandle x 1) = padRows (orbitMatrix x) := by
  ext ⟨⟨i, s⟩, m⟩ l
  induction i using Fin.lastCases <;> simp [padRows, orbitMatrix_eq, adMatrix_one]

theorem relatorDifferential_addHandle_one (x : SUTwoTuple (Fin g × Fin 2)) (k : Fin 3)
    (j : Fin g × Fin 2) (l : Fin 3) :
    relatorDifferential (addHandle x 1) k (oldSlot j, l) = relatorDifferential x k (j, l) := by
  simp only [relatorDifferential, differentialMatrix, Matrix.of_apply]
  refine velocity_eq_of_forall_apply_eq (fun t => ?_) k
  rw [relatorValue_succ]
  have h : ∀ v : SUTwoGroup, (fun c => update (addHandle x 1) (oldSlot j) v (oldSlot c)) =
      update x j v := fun v => by
    funext c
    by_cases hc : c = j
    · simp [hc]
    · rw [update_of_ne hc, update_of_ne fun e => hc ?_, addHandle_oldSlot]
      simpa [oldSlot, Prod.ext_iff] using e
  rw [addHandle_oldSlot, h]
  simp [oldSlot, update_of_ne, (Fin.castSucc_lt_last _).ne']

/-! ### The intersection number -/

variable {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}

/-- A meeting of the stabilised pair is an old one with the new generators at `1`. -/
theorem eq_snoc_of_stabilised_meeting {u v : SUTwoTuple (Fin (g + 1))}
    (e : stabiliseIsotopy Φ 1 (restriction (stabiliseLeft wU) u) =
      restriction (stabiliseRight wV) v) :
    u = Fin.snoc (α := fun _ => SUTwoGroup) (Fin.init u) 1 ∧
      v = Fin.snoc (α := fun _ => SUTwoGroup) (Fin.init v) 1 ∧
      Φ 1 (restriction wU (Fin.init u)) = restriction wV (Fin.init v) := by
  rw [restriction_stabiliseLeft, restriction_stabiliseRight, ← Function.comp_apply
    (f := stabiliseIsotopy Φ 1), stabiliseIsotopy_stabiliseMap] at e
  have hu : u (Fin.last g) = 1 := by simpa [stabiliseMap] using congrFun e (Fin.last g, 0)
  have hv : v (Fin.last g) = 1 := by simpa [stabiliseMap] using (congrFun e (Fin.last g, 1)).symm
  refine ⟨?_, ?_, funext fun j => ?_⟩
  · rw [← hu, Fin.snoc_init_self]
  · rw [← hv, Fin.snoc_init_self]
  · simpa [stabiliseMap, addHandle_oldSlot] using congrFun e (oldSlot j)

/-- Stabilisation negates the intersection number. -/
theorem HasIntersectionNumber.stabilise (h : IsSplittingPair wU wV) (hΦ : IsAmbientIsotopy Φ)
    {n : ℤ} (H : HasIntersectionNumber wU wV Φ n) :
    HasIntersectionNumber (stabiliseLeft wU) (stabiliseRight wV) (stabiliseIsotopy Φ) (-n) := by
  classical
  obtain ⟨hdet, -, -, R, s, hR, hex, rfl⟩ := H
  have hs := h.stabilise
  have hΨ := hΦ.stabilise.isEquivariantIsotopy
  let pad : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) →
      SUTwoTuple (Fin (g + 1)) × SUTwoTuple (Fin (g + 1)) := fun p =>
    (Fin.snoc (α := fun _ => SUTwoGroup) p.1 1, Fin.snoc (α := fun _ => SUTwoGroup) p.2 1)
  have hpad : ∀ p, (Fin.init (pad p).1, Fin.init (pad p).2) = p := fun p => by simp [pad]
  have hinj : Injective pad := fun p q e => by rw [← hpad p, ← hpad q, e]
  refine ⟨hs.isUnit_det.ne_zero, hΨ,
    ⟨hs.handlebodyImage_left_subset, hs.handlebodyImage_right_subset⟩, R.image pad,
    fun q => (-1) ^ (g + 1) * s (Fin.init q.1, Fin.init q.2), fun q hq => ?_,
    fun u v hu hv e => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hu, hv, hsig⟩ := hR p hp
    obtain ⟨he, -, hfr⟩ := hsig
    have hg : 0 < g := (hR p hp).2.2.pos
    have hu' := (isIrreducibleTuple_snoc_one p.1).2 hu
    have hv' := (isIrreducibleTuple_snoc_one p.2).2 hv
    simp only [hpad p]
    refine ⟨hu', hv', ?_, ⟨(isSignDefinedAt_isotopy hΨ hs.relator_left
      (hs.handlebodyImage_left_subset ⟨_, hu', rfl⟩)).isTangentAt,
      (isSignDefinedAt_restriction hs.relator_right _).isTangentAt⟩, ?_⟩
    · rw [restriction_stabiliseLeft, restriction_stabiliseRight, stabiliseIsotopy_stabiliseMap,
        stabiliseMap_snoc_one, stabiliseMap_snoc_one, he]
    · simp only [pad, restriction_stabiliseLeft, restriction_stabiliseRight,
        stabiliseIsotopy_stabiliseMap, differentialMatrix_stabiliseMap, stabiliseMap_snoc_one,
        orbitMatrix_snoc_one, orbitMatrix_addHandle_one]
      exact hfr.stabilise hg (relatorDifferential_addHandle_one _)
  · obtain ⟨eu, ev, e'⟩ := eq_snoc_of_stabilised_meeting e
    rw [eu, isIrreducibleTuple_snoc_one] at hu
    rw [ev, isIrreducibleTuple_snoc_one] at hv
    obtain ⟨p, ⟨hp, k, hk⟩, huniq⟩ := hex _ _ hu hv e'
    refine ⟨pad p, ⟨Finset.mem_image_of_mem _ hp, k, ?_, ?_⟩, ?_⟩
    · rw [eu, conjugate_snoc_one, hk.1]
    · rw [ev, conjugate_snoc_one, hk.2]
    · rintro q ⟨hq, l, hl⟩
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hq
      refine congrArg pad (huniq p' ⟨hp', l, ?_, ?_⟩)
      · simpa [pad, conjugate_snoc_one] using congrArg Fin.init hl.1
      · simpa [pad, conjugate_snoc_one] using congrArg Fin.init hl.2
  · simp only [Finset.sum_image hinj.injOn, hpad, ← Finset.mul_sum, det_stabilise, Int.sign_mul]
    rcases neg_one_pow_eq_or ℤ g with hg | hg <;> simp [pow_succ, hg]

end Canon.CassonHeegaard

end
