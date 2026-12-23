import Canon.Other.Proofs.Lemmas.Manifold.Casson.HandlebodyMeeting
import Canon.Other.Proofs.Lemmas.Manifold.Casson.QuaternionExample
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The intersection number of moved handlebody images is well defined

The time-one map of an equivariant isotopy after restriction to the surface has a differential
that kills the relation and commutes with conjugation, so its local signs are well defined. So for
words satisfying the relation the sum of the signs does not depend on the chosen meetings.

## Main results

* `Canon.CassonHeegaard.isSignDefinedAt_isotopy`
* `Canon.CassonHeegaard.HasIntersectionNumber.unique`
-/

noncomputable section

open Matrix Filter Topology
open scoped ContDiff

namespace Canon.CassonHeegaard

open CharacterVariety (ofCoords toCoords ofCoords_add ofCoords_smul self_mul_star_suTwo)

variable {g : ℕ}

/-- A curve differentiable at `0` through an irreducible tuple stays irreducible for a while. -/
theorem HasTangents.eventually_isIrreducible {ι : Type*} {c : ℝ → SUTwoTuple ι}
    (hc : HasTangents c) (h : IsIrreducibleTuple (c 0)) :
    ∀ᶠ t in 𝓝 0, IsIrreducibleTuple (c t) := by
  obtain ⟨i, j, hij⟩ := (isIrreducibleTuple_iff _).1 h
  obtain ⟨r, s, hrs⟩ : ∃ r s, ((c 0 i * c 0 j : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) r s -
      ((c 0 j * c 0 i : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) r s ≠ 0 := by
    by_contra! he
    exact hij (Subtype.ext (Matrix.ext fun r s => sub_eq_zero.1 (he r s)))
  obtain ⟨A, hA⟩ := hc i
  obtain ⟨B, hB⟩ := hc j
  refine (((hA.mul hB r s).continuousAt.sub (hB.mul hA r s).continuousAt).eventually_ne hrs).mono
    fun t ht => (isIrreducibleTuple_iff _).2 ⟨i, j, fun e => ht ?_⟩
  exact sub_eq_zero.2 (congrArg (fun M : SUTwoGroup => (M : Matrix (Fin 2) (Fin 2) ℂ) r s) e.eq)

/-- Irreducibility is an open condition. -/
theorem isOpen_setOf_isIrreducibleTuple (ι : Type*) :
    IsOpen {u : SUTwoTuple ι | IsIrreducibleTuple u} := by
  simp only [isIrreducibleTuple_iff, commute_iff_eq, Set.ofPred_exists]
  exact isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_ne_fun
    ((continuous_apply i).mul (continuous_apply j)) ((continuous_apply j).mul (continuous_apply i))

/-- Curves of tuples that agree near time `0` have the same velocity. -/
theorem velocity_congr {ι : Type*} {c d : ℝ → SUTwoTuple ι} (h : c =ᶠ[𝓝 0] d) :
    velocity c = velocity d := by
  have he : ∀ (i : ι) (r s : Fin 2),
      deriv (fun t => (c t i : Matrix (Fin 2) (Fin 2) ℂ) r s) 0 =
        deriv (fun t => (d t i : Matrix (Fin 2) (Fin 2) ℂ) r s) 0 := fun i r s =>
    EventuallyEq.deriv_eq (h.mono fun t ht =>
      congrArg (fun a : SUTwoTuple ι => (a i : Matrix (Fin 2) (Fin 2) ℂ) r s) ht)
  funext j
  simp only [velocity, he, h.eq_of_nhds]

/-- A conjugate of a representation of the surface is one. -/
theorem conjugate_mem {x : SUTwoTuple (Fin g × Fin 2)} (hx : x ∈ surfaceRepresentations g)
    (k : SUTwoGroup) : conjugate k x ∈ surfaceRepresentations g := by
  refine ⟨?_, hx.2.conj k⟩
  have h := congrFun (wordMap_conjugate (fun _ : Unit => SurfaceWord.orientableWord g) k x) ()
  refine h.trans ?_
  simp [conjugate, show wordMap (fun _ : Unit => SurfaceWord.orientableWord g) x () = 1 from hx.1]

variable {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}

/-- Along curves of representations the time-one map is differentiable, with a linear
differential. -/
theorem IsEquivariantIsotopy.exists_differential (hΦ : IsEquivariantIsotopy Φ)
    (x : SUTwoTuple (Fin g × Fin 2)) :
    ∃ L : ((Fin g × Fin 2) × Fin 3 → ℝ) →ₗ[ℝ] ((Fin g × Fin 2) × Fin 3 → ℝ), ∀ c,
      c 0 = x → HasTangents c → (∀ᶠ t in 𝓝 0, c t ∈ surfaceRepresentations g) →
        HasTangents (fun t => Φ 1 (c t)) ∧ velocity (fun t => Φ 1 (c t)) = L (velocity c) := by
  obtain ⟨F, G, hF, -, hFG⟩ := hΦ.smooth
  have hF1 : DifferentiableAt ℝ (F 1) (entries x) :=
    ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
  let T : ((Fin g × Fin 2) × Fin 3 → ℝ) →ₗ[ℝ] (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) :=
    { toFun := fun a j r s =>
        ((x j : Matrix (Fin 2) (Fin 2) ℂ) * ofCoords (fun l => a (j, l))) r s
      map_add' := fun a b => by
        funext j r s
        simp only [Pi.add_apply, ← Matrix.add_apply, ← Matrix.mul_add, ← ofCoords_add]
        rfl
      map_smul' := fun t a => by
        funext j r s
        simp only [Pi.smul_apply, RingHom.id_apply, ← Matrix.smul_apply, ← Matrix.mul_smul,
          ← ofCoords_smul]
        rfl }
  let V : (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] ((Fin g × Fin 2) × Fin 3 → ℝ) :=
    { toFun := fun w p => toCoords (star (Φ 1 x p.1 : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.of (w p.1)) p.2
      map_add' := fun a b => by
        funext p
        simp only [Pi.add_apply, ← Matrix.of_add_of, Matrix.mul_add, map_add]
      map_smul' := fun t a => by
        funext p
        simp only [Pi.smul_apply, ← Matrix.smul_of, Matrix.mul_smul, map_smul, RingHom.id_apply] }
  refine ⟨V.comp ((fderiv ℝ (F 1) (entries x)).toLinearMap.comp T), fun c hcx hc hS => ?_⟩
  subst hcx
  choose D hD using hc
  have hT : T (velocity c) = fun j r s => D j r s := by
    funext j r s
    change ((c 0 j : Matrix (Fin 2) (Fin 2) ℂ) * ofCoords (fun l => velocity c (j, l))) r s = _
    simp only [velocity_eq hD]
    rw [(hD j).ofCoords_toCoords, ← mul_assoc, self_mul_star_suTwo, one_mul]
  have hc' : HasDerivAt (fun t => entries (c t)) (fun j r s => D j r s) 0 :=
    hasDerivAt_pi.2 fun j => hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun s => hD j r s
  have hd := (hF1.hasFDerivAt.comp_hasDerivAt 0 hc').congr_of_eventuallyEq
    (f₁ := fun t => entries (Φ 1 (c t))) (hS.mono fun t ht => ((hFG 1 _ ht).1).symm)
  have hE : ∀ j, HasTangent (fun t => Φ 1 (c t) j)
      (Matrix.of (fderiv ℝ (F 1) (entries (c 0)) (fun j r s => D j r s) j)) := fun j r s =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1 hd j) r) s
  refine ⟨fun j => ⟨_, hE j⟩, funext fun p => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hT]
  exact velocity_eq hE p.1 p.2

variable (hΦ : IsEquivariantIsotopy Φ) {w : Fin g × Fin 2 → FreeGroup (Fin g)}
  (hw : FreeGroup.lift w (SurfaceWord.orientableWord g) = 1) {u : SUTwoTuple (Fin g)}
include hΦ hw

/-- Where restriction is irreducible, the moved restriction is differentiable along curves, with
velocities given by its differential matrix. -/
theorem velocity_isotopy_restriction (hu : restriction w u ∈ surfaceRepresentations g)
    {c : ℝ → SUTwoTuple (Fin g)} (hcu : c 0 = u) (hc : HasTangents c) :
    (∀ᶠ t in 𝓝 0, restriction w (c t) ∈ surfaceRepresentations g) ∧
      HasTangents (fun t => Φ 1 (restriction w (c t))) ∧
      velocity (fun t => Φ 1 (restriction w (c t))) =
        differentialMatrix (Φ 1 ∘ restriction w) u *ᵥ velocity c := by
  have hS : ∀ d : ℝ → SUTwoTuple (Fin g), d 0 = u → HasTangents d →
      ∀ᶠ t in 𝓝 0, restriction w (d t) ∈ surfaceRepresentations g := fun d hd0 hd => by
    have hirr : IsIrreducibleTuple (restriction w (d 0)) := hd0 ▸ hu.2
    exact ((hasTangents_wordMap w hd).eventually_isIrreducible hirr).mono
      fun t ht => ⟨relatorValue_restriction hw _, ht⟩
  obtain ⟨L, hL⟩ := hΦ.exists_differential (restriction w u)
  have key : ∀ d : ℝ → SUTwoTuple (Fin g), d 0 = u → HasTangents d →
      HasTangents (fun t => Φ 1 (restriction w (d t))) ∧
        velocity (fun t => Φ 1 (restriction w (d t))) =
          (L.comp (Matrix.toLin' (differentialMatrix (restriction w) u))) (velocity d) :=
    fun d hd0 hd => by
    obtain ⟨h1, h2⟩ := hL (fun t => restriction w (d t)) (congrArg _ hd0)
      (hasTangents_wordMap w hd) (hS d hd0 hd)
    refine ⟨h1, h2.trans ?_⟩
    rw [LinearMap.comp_apply, Matrix.toLin'_apply]
    exact congrArg L (velocity_wordMap w hd0 hd)
  exact ⟨hS c hcu hc, (key c hcu hc).1, velocity_comp_eq_mulVec (f := Φ 1 ∘ restriction w) _
    (fun d hd0 hd => (key d hd0 hd).2) hcu hc⟩

/-- The time-one map after restriction to the surface has well-defined signs where the
restriction is irreducible. -/
theorem isSignDefinedAt_isotopy (hu : restriction w u ∈ surfaceRepresentations g) :
    IsSignDefinedAt (Φ 1 ∘ restriction w) u := by
  have hconj : ∀ {x : SUTwoTuple (Fin g)}, restriction w x ∈ surfaceRepresentations g → ∀ k,
      Φ 1 (restriction w (conjugate k x)) = conjugate k (Φ 1 (restriction w x)) := fun hx k => by
    rw [restriction_eq_wordMap, wordMap_conjugate]
    exact hΦ.map_conjugate 1 _ hx k
  refine ⟨fun k => ?_, ((hΦ.bijOn 1).mapsTo hu).1, ?_, ?_, hconj hu, fun k => ?_⟩
  · obtain ⟨F, G, hF, -, hFG⟩ := hΦ.smooth
    obtain ⟨R, hR, hRw⟩ := (isSmoothFamily_wordMap w).exists_differentiableAt 0 (conjugate k u)
    have hku : IsIrreducibleTuple (restriction w (conjugate k u)) := by
      rw [restriction_eq_wordMap, wordMap_conjugate]
      exact hu.2.conj k
    refine ⟨F 1 ∘ R, DifferentiableAt.comp _
      (((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _) hR, ?_⟩
    filter_upwards [hRw, (continuous_restriction w).continuousAt.preimage_mem_nhds
      ((isOpen_setOf_isIrreducibleTuple _).mem_nhds hku)] with x hx hxi
    exact (congrArg (F 1) hx).trans (hFG 1 _ ⟨relatorValue_restriction hw x, hxi⟩).1
  · ext l ⟨j, m⟩
    let c := fun t => Function.update u j (u j * oneParameter m t)
    have hc : HasTangents c := hasTangents_update u j m
    have hcu : c 0 = u := by simp [c, oneParameter_zero]
    obtain ⟨hev, hT, hv⟩ := velocity_isotopy_restriction hΦ hw hu hcu hc
    have h := velocity_wordMap (fun _ : Unit => SurfaceWord.orientableWord g)
      (u := Φ 1 (restriction w u)) (c := fun t => Φ 1 (restriction w (c t))) (by rw [hcu]) hT
    rw [hv, velocity_update, Matrix.mulVec_single_one] at h
    have h0 : velocity (fun t => wordMap (fun _ : Unit => SurfaceWord.orientableWord g)
        (Φ 1 (restriction w (c t)))) = 0 := by
      refine (velocity_congr (d := fun _ _ => 1)
        (hev.mono fun t ht => funext fun _ => ((hΦ.bijOn 1).mapsTo ht).1)).trans ?_
      funext p
      rw [velocity_eq (D := fun _ => 0) (fun _ => hasTangent_const 1) p.1 p.2]
      simp
    rw [h0] at h
    exact (congrFun h ((), l)).symm
  · ext r l
    obtain ⟨-, -, hv⟩ := velocity_isotopy_restriction hΦ hw hu
      (c := fun t => conjugate (oneParameter l t) u)
      (by funext i; simp [conjugate, oneParameter_zero]) (hasTangents_orbit u l)
    simp only [hconj hu] at hv
    exact (congrFun hv r).symm
  · ext r ⟨j, m⟩
    let c := fun t => Function.update u j (u j * oneParameter m t)
    have hc : HasTangents c := hasTangents_update u j m
    have hcu : c 0 = u := by simp [c, oneParameter_zero]
    have hku : restriction w (conjugate k u) ∈ surfaceRepresentations g := by
      rw [restriction_eq_wordMap, wordMap_conjugate]
      exact conjugate_mem hu k
    obtain ⟨hev, hT, hv⟩ := velocity_isotopy_restriction hΦ hw hu hcu hc
    obtain ⟨-, -, hv'⟩ := velocity_isotopy_restriction hΦ hw hku
      (c := fun t => conjugate k (c t)) (by rw [hcu]) fun i => by
        obtain ⟨D, hD⟩ := hc i
        obtain ⟨E, hE, -⟩ := hD.conj k
        exact ⟨E, hE⟩
    rw [velocity_congr (d := fun t => conjugate k (Φ 1 (restriction w (c t))))
        (hev.mono fun t ht => hconj ht k),
      velocity_conjugate k hT, hv, velocity_conjugate k hc, velocity_update,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at hv'
    exact (congrFun hv' r).symm

omit hΦ hw

/-- For words that satisfy the relation there is at most one intersection number. -/
theorem HasIntersectionNumber.unique {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hU : FreeGroup.lift wU (SurfaceWord.orientableWord g) = 1)
    (hV : FreeGroup.lift wV (SurfaceWord.orientableWord g) = 1)
    {n n' : ℤ} (H : HasIntersectionNumber wU wV Φ n) (H' : HasIntersectionNumber wU wV Φ n') :
    n = n' := by
  obtain ⟨-, hΦ, ⟨hsU, -⟩, R, s, hR, hex, rfl⟩ := H
  obtain ⟨-, -, -, R', s', hR', hex', rfl⟩ := H'
  congr 1
  have hmem : ∀ {u : SUTwoTuple (Fin g)}, IsIrreducibleTuple u →
      restriction wU u ∈ surfaceRepresentations g := fun hu => hsU ⟨_, hu, rfl⟩
  have hinv : ∀ {k} {x y : SUTwoTuple (Fin g)}, conjugate k x = y → conjugate k⁻¹ y = x :=
    fun h => by
      subst h
      funext i
      simp [conjugate, mul_assoc]
  have hcomp : ∀ {j k} {x y z : SUTwoTuple (Fin g)}, conjugate k x = y → conjugate j y = z →
      conjugate (j * k) x = z := fun h h' => by
    subst h h'
    funext i
    simp [conjugate, mul_assoc]
  have hone : ∀ x : SUTwoTuple (Fin g), conjugate 1 x = x := fun x => by
    funext i
    simp [conjugate]
  have hmeet : ∀ p ∈ R, ∃ q ∈ R', ∃ k, conjugate k q.1 = p.1 ∧ conjugate k q.2 = p.2 :=
    fun p hp => by
      obtain ⟨hu, hv, hs⟩ := hR p hp
      obtain ⟨q, ⟨hq, k, hk⟩, -⟩ := hex' p.1 p.2 hu hv hs.1
      exact ⟨q, hq, k, hk⟩
  choose q hq k hk using hmeet
  refine Finset.sum_bij (fun p hp => q p hp) hq (fun a ha b hb e => ?_) (fun p' hp' => ?_)
    fun p hp => ?_
  · obtain ⟨hu, hv, hs⟩ := hR a ha
    refine (hex a.1 a.2 hu hv hs.1).unique ⟨ha, 1, hone _, hone _⟩
      ⟨hb, k a ha * (k b hb)⁻¹, ?_, ?_⟩
    · exact hcomp (hinv (hk b hb).1) (e ▸ (hk a ha).1)
    · exact hcomp (hinv (hk b hb).2) (e ▸ (hk a ha).2)
  · obtain ⟨hu, hv, hs⟩ := hR' p' hp'
    obtain ⟨p, ⟨hp, l, hl⟩, -⟩ := hex p'.1 p'.2 hu hv hs.1
    exact ⟨p, hp, (hex' p'.1 p'.2 hu hv hs.1).unique
      ⟨hq p hp, l * k p hp, hcomp (hk p hp).1 hl.1, hcomp (hk p hp).2 hl.2⟩
      ⟨hp', 1, hone _, hone _⟩⟩
  · obtain ⟨hu, hv, hs⟩ := hR p hp
    obtain ⟨hu', hv', hs'⟩ := hR' _ (hq p hp)
    have hf := isSignDefinedAt_isotopy hΦ hU (hmem hu)
    have hh := isSignDefinedAt_restriction hV p.2
    refine HasLocalSign.unique ?_ hs'
    rw [← hinv (hk p hp).1, ← hinv (hk p hp).2]
    exact hs.conj hf hh _

end Canon.CassonHeegaard
