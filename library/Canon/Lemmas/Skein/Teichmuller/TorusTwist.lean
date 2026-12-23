import Canon.Lemmas.Skein.Teichmuller.TorusOrientation
import Canon.Topology.Isotopy

/-!
# The Dehn twist moves the two triangles of the punctured torus

The Dehn twist `(a, b) ↦ (a b, b)` of the once-punctured torus `S¹ × S¹ ∖ {(1, 1)}` carries
the two triangles of `TorusTriangulation.torusIdealTriangulation` to two triangles that no
homeomorphism isotopic to the identity carries back, whatever the faces are matched with and
however they are reparametrised, as long as sides go to sides:
`TorusTriangulation.not_exists_twist_eq`.

The proof follows a loop that crosses the edges `b = 1` and `a = b` once each. The total change
of angle of its first coordinate is `0`, and stays `0` for every loop made of a path in one face
from the first edge to the second and a path in one face back, since the first coordinate of the
square is the same on both sides of these two edges. A map homotopic to the identity keeps this
number, and the twist turns it into `2π`.

## Main definitions

* `TorusTriangulation.twist`: the Dehn twist of the punctured torus.
* `TorusTriangulation.homotopicToId X`: the subgroup of the homeomorphisms of `X` that are
  homotopic to the identity.

## Main results

* `TorusTriangulation.normalClosure_isotopic_le`: the normal closure of the homeomorphisms
  isotopic to the identity lies in `homotopicToId X`.
* `TorusTriangulation.dAng_add_dAng_of_homotopic`: a map homotopic to the identity keeps the
  total change of angle along two paths that close up.
* `TorusTriangulation.not_exists_twist_eq`: the statement above.
-/

noncomputable section

open Set unitInterval CombinatorialTriangulation Real Topology TorusWinding

namespace TorusTriangulation

attribute [local instance] contractibleSpace_I locallyPathConnectedSpace_I

/-- `ang` turns sums into products. -/
theorem ang_add (a b : ℝ) : ang (a + b) = ang a * ang b := by
  simp only [ang, mul_add, Circle.exp_add]

/-- The Dehn twist `(a, b) ↦ (a b, b)` of the punctured torus, with inverse
`(a, b) ↦ (a b⁻¹, b)`; it fixes the puncture `(1, 1)`. -/
def twist : torusPunctured.carrier ≃ₜ torusPunctured.carrier where
  toFun z := ⟨(z.1.1 * z.1.2, z.1.2), mem_carrier.2 fun e => mem_carrier.1 z.2 (Prod.ext
    (by simpa [(Prod.mk.inj e).2] using (Prod.mk.inj e).1) (Prod.mk.inj e).2)⟩
  invFun z := ⟨(z.1.1 * z.1.2⁻¹, z.1.2), mem_carrier.2 fun e => mem_carrier.1 z.2 (Prod.ext
    (by simpa [(Prod.mk.inj e).2] using (Prod.mk.inj e).1) (Prod.mk.inj e).2)⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)
  continuous_toFun := Continuous.subtype_mk
    (((continuous_fst.comp continuous_subtype_val).mul
      (continuous_snd.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk
    (((continuous_fst.comp continuous_subtype_val).mul
      (continuous_snd.comp continuous_subtype_val).inv).prodMk
      (continuous_snd.comp continuous_subtype_val)) _

section Homotopic

variable (X : Type*) [TopologicalSpace X]

/-- The homeomorphisms of a space that are homotopic to the identity. -/
def homotopicToId : Subgroup (X ≃ₜ X) where
  carrier := {h | ContinuousMap.Homotopic (ContinuousMap.id X) (h : C(X, X))}
  one_mem' := ContinuousMap.Homotopic.refl _
  mul_mem' {a b} ha hb := by
    have := ContinuousMap.Homotopic.comp ha hb
    rwa [ContinuousMap.id_comp] at this
  inv_mem' {a} ha := by
    have h := ContinuousMap.Homotopic.comp ha
      (ContinuousMap.Homotopic.refl ((a⁻¹ : X ≃ₜ X) : C(X, X)))
    rw [ContinuousMap.id_comp] at h
    have e : (a : C(X, X)).comp ((a⁻¹ : X ≃ₜ X) : C(X, X)) = ContinuousMap.id X :=
      ContinuousMap.ext fun x => a.apply_symm_apply x
    rw [e] at h
    exact h.symm

instance homotopicToId_normal : (homotopicToId X).Normal where
  conj_mem a ha g := by
    have h := ContinuousMap.Homotopic.comp
      (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl (g : C(X, X))) ha)
      (ContinuousMap.Homotopic.refl ((g⁻¹ : X ≃ₜ X) : C(X, X)))
    have e : ((g : C(X, X)).comp (ContinuousMap.id X)).comp ((g⁻¹ : X ≃ₜ X) : C(X, X)) =
        ContinuousMap.id X := ContinuousMap.ext fun x => g.apply_symm_apply x
    rw [e] at h
    exact h

variable {X}

/-- A homeomorphism in the normal closure of those isotopic to the identity is homotopic to the
identity. -/
theorem normalClosure_isotopic_le :
    Subgroup.normalClosure {f : X ≃ₜ X | (Homeomorph.refl X).IsotopicB f} ≤ homotopicToId X :=
  Subgroup.normalClosure_le_normal fun _ ⟨H, _⟩ => ⟨H⟩

end Homotopic

/-- A map homotopic to the identity keeps the total change of angle along two paths that close
up, measured through any map to the circle. -/
theorem dAng_add_dAng_of_homotopic {X : Type} [TopologicalSpace X] (p : C(X, Circle))
    {k : C(X, X)} (hk : ContinuousMap.Homotopic (ContinuousMap.id X) k) (a b : C(I, X))
    (h₁ : a 1 = b 0) (h₂ : b 1 = a 0) :
    dAng (fun s => p (k (a s))) + dAng (fun s => p (k (b s))) =
      dAng (fun s => p (a s)) + dAng (fun s => p (b s)) := by
  obtain ⟨K⟩ := hk
  have hc : ∀ c : C(I, X), Continuous fun t : I => dAng fun s => p (K (t, c s)) := fun c =>
    continuous_dAng ⟨fun q => p (K (q.1, c q.2)), by fun_prop⟩
  have hexp : ∀ t : I,
      Circle.exp (dAng (fun s => p (K (t, a s))) + dAng (fun s => p (K (t, b s)))) = 1 :=
    fun t => by
      rw [Circle.exp_add, exp_dAng (by fun_prop), exp_dAng (by fun_prop)]
      rw [h₁, h₂, div_mul_div_cancel, div_self']
  have key := Circle.isCoveringMap_exp.eq_of_comp_eq ((hc a).add (hc b))
    (continuous_const (y := dAng (fun s => p (K (0, a s))) + dAng (fun s => p (K (0, b s)))))
    (funext fun t => by
      simp only [Function.comp_apply, Pi.add_apply]
      rw [hexp t, hexp 0]) 0 rfl
  have := congr_fun key 1
  simpa using this

theorem continuous_sq_fst (f : Fin 2) :
    Continuous fun x : stdSimplex ℝ (Fin 3) => (sq f x).1 := by
  have hc : ∀ j, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j :=
    fun j => (continuous_apply j).comp continuous_subtype_val
  fin_cases f
  · exact (hc 1).add (hc 2)
  · exact hc 0

theorem continuous_sq_snd (f : Fin 2) :
    Continuous fun x : stdSimplex ℝ (Fin 3) => (sq f x).2 := by
  have hc : ∀ j, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j :=
    fun j => (continuous_apply j).comp continuous_subtype_val
  fin_cases f
  · exact hc 2
  · exact continuous_const.sub (hc 2)

/-- The change of angle of the first coordinate along a path inside a face is read off the
square. -/
theorem dAng_fst_face (f : Fin 2) (a : C(I, ↥idealTriangle)) :
    dAng (fun s => (torusRealization.toFun ⟨f, a s⟩).1.1) =
      2 * π * (sq f (a 1).1).1 - 2 * π * (sq f (a 0).1).1 :=
  dAng_eq (g := fun s => (torusRealization.toFun ⟨f, a s⟩).1.1)
    (continuous_ang.comp ((continuous_sq_fst f).comp
      (continuous_subtype_val.comp a.continuous)))
    ⟨fun s => 2 * π * (sq f (a s).1).1, continuous_const.mul ((continuous_sq_fst f).comp
      (continuous_subtype_val.comp a.continuous))⟩ fun _ => rfl

/-- The change of angle of the first coordinate along the twist of a path inside a face. -/
theorem dAng_fst_twist_face (f : Fin 2) (a : C(I, ↥idealTriangle)) :
    dAng (fun s => (twist (torusRealization.toFun ⟨f, a s⟩)).1.1) =
      2 * π * ((sq f (a 1).1).1 + (sq f (a 1).1).2) -
        2 * π * ((sq f (a 0).1).1 + (sq f (a 0).1).2) :=
  dAng_eq (g := fun s => (twist (torusRealization.toFun ⟨f, a s⟩)).1.1)
    (continuous_ang.comp (((continuous_sq_fst f).comp
      (continuous_subtype_val.comp a.continuous)).add ((continuous_sq_snd f).comp
      (continuous_subtype_val.comp a.continuous))) |>.congr fun _ => ang_add _ _)
    ⟨fun s => 2 * π * ((sq f (a s).1).1 + (sq f (a s).1).2), continuous_const.mul
      (((continuous_sq_fst f).comp (continuous_subtype_val.comp a.continuous)).add
        ((continuous_sq_snd f).comp (continuous_subtype_val.comp a.continuous)))⟩
    fun _ => ang_add _ _

/-- On the sides `x₁ = 0` and `x₂ = 0` of a face, the first coordinate of the square lies
strictly between `0` and `1`. -/
theorem sq_fst_mem_Ioo (f : Fin 2) (x : ↥idealTriangle) {j : Fin 3} (hj : j ≠ 0)
    (hx : x.1.1 j = 0) : (sq f x.1).1 ∈ Ioo (0 : ℝ) 1 := by
  have h0 := x.1.2.1
  have hs := sum_three x.1
  have n0 := x.2 0
  have n1 := x.2 1
  have n2 := x.2 2
  have p0 := h0 0
  have p1 := h0 1
  have p2 := h0 2
  have l0 : x.1.1 0 < 1 := lt_of_le_of_ne (by linarith) n0
  have l1 : x.1.1 1 < 1 := lt_of_le_of_ne (by linarith) n1
  have l2 : x.1.1 2 < 1 := lt_of_le_of_ne (by linarith) n2
  obtain rfl | rfl : j = 1 ∨ j = 2 := by
    clear hx
    revert j
    decide
  all_goals
    rcases (by decide : ∀ f : Fin 2, f = 0 ∨ f = 1) f with rfl | rfl
    · rw [sq_zero]
      constructor <;> linarith
    · rw [sq_one]
      constructor <;> linarith

/-- Two points of the sides `x₁ = 0`, or of the sides `x₂ = 0`, of two faces that are glued have
the same first coordinate in the square. -/
theorem sq_fst_eq_of_toFun_eq {f f' : Fin 2} {x y : ↥idealTriangle} {j : Fin 3}
    (hj : j ≠ 0) (hx : x.1.1 j = 0) (hy : y.1.1 j = 0)
    (h : torusRealization.toFun ⟨f, x⟩ = torusRealization.toFun ⟨f', y⟩) :
    (sq f x.1).1 = (sq f' y.1).1 := by
  have e : ang (sq f x.1).1 = ang (sq f' y.1).1 :=
    congrArg (fun z : torusPunctured.carrier => z.1.1) h
  have mx := sq_fst_mem_Ioo f x hj hx
  have my := sq_fst_mem_Ioo f' y hj hy
  rcases (ang_eq_iff ⟨mx.1.le, mx.2.le⟩ ⟨my.1.le, my.2.le⟩).1 e with
    h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h mx.1.ne'
  · exact absurd h mx.2.ne

/-- The points `(1/2, b, c)` of the ideal triangle, for `b` and `c` in the unit interval with
`b + c = 1 / 2`. -/
theorem half_mem_idealTriangle {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + c = 1 / 2) :
    mk3 (1 / 2) b c (by norm_num) hb hc (by linarith) ∈ idealTriangle := by
  intro j
  fin_cases j
  · change (1 / 2 : ℝ) ≠ 1
    norm_num
  · change b ≠ 1
    linarith
  · change c ≠ 1
    linarith

/-- The segment from `(1/2, 1/2, 0)` to `(1/2, 0, 1/2)` in the ideal triangle. -/
def segmentA : C(I, ↥idealTriangle) where
  toFun s := ⟨mk3 (1 / 2) ((1 - s) / 2) (s / 2) (by norm_num) (by linarith [s.2.2])
    (by linarith [s.2.1]) (by ring), half_mem_idealTriangle _ _ (by ring)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
    fin_cases j
    · exact continuous_const
    · exact (continuous_const.sub continuous_subtype_val).div_const 2
    · exact continuous_subtype_val.div_const 2

/-- The segment from `(1/2, 0, 1/2)` to `(1/2, 1/2, 0)` in the ideal triangle. -/
def segmentB : C(I, ↥idealTriangle) where
  toFun s := ⟨mk3 (1 / 2) (s / 2) ((1 - s) / 2) (by norm_num) (by linarith [s.2.1])
    (by linarith [s.2.2]) (by ring), half_mem_idealTriangle _ _ (by ring)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
    fin_cases j
    · exact continuous_const
    · exact continuous_subtype_val.div_const 2
    · exact (continuous_const.sub continuous_subtype_val).div_const 2

/-- The Dehn twist moves the two triangles of the punctured torus: no homeomorphism `h` in the
normal closure of those isotopic to the identity carries them onto their twists, whatever
matching `ν` of the faces and whatever reparametrisations `φ` of the ideal triangle that keep
each side are used. -/
theorem not_exists_twist_eq :
    ¬ ∃ h ∈ Subgroup.normalClosure {f : torusPunctured.carrier ≃ₜ torusPunctured.carrier |
        (Homeomorph.refl _).IsotopicB f},
      ∃ ν : Fin 2 ≃ Fin 2, ∀ f, ∃ φ : ↥idealTriangle ≃ₜ ↥idealTriangle,
        (∀ x j, (φ x).1.1 j = 0 ↔ x.1.1 j = 0) ∧
          ∀ x, twist (torusRealization.toFun ⟨ν f, x⟩) =
            h (torusRealization.toFun ⟨f, φ x⟩) := by
  rintro ⟨h, hh, ν, hν⟩
  have hh' : ContinuousMap.Homotopic (ContinuousMap.id torusPunctured.carrier)
      (h : C(torusPunctured.carrier, torusPunctured.carrier)) := normalClosure_isotopic_le hh
  obtain ⟨φA, hφA, eA⟩ := hν (ν.symm 0)
  obtain ⟨φB, hφB, eB⟩ := hν (ν.symm 1)
  simp only [Equiv.apply_symm_apply] at eA eB
  let a : C(I, ↥idealTriangle) :=
    ⟨fun s => φA (segmentA s), φA.continuous.comp segmentA.continuous⟩
  let b : C(I, ↥idealTriangle) :=
    ⟨fun s => φB (segmentB s), φB.continuous.comp segmentB.continuous⟩
  let γA : C(I, torusPunctured.carrier) :=
    ⟨fun s => torusRealization.toFun ⟨ν.symm 0, a s⟩, torusRealization.toFun.continuous.comp
      (continuous_sigmaMk.comp a.continuous)⟩
  let γB : C(I, torusPunctured.carrier) :=
    ⟨fun s => torusRealization.toFun ⟨ν.symm 1, b s⟩, torusRealization.toFun.continuous.comp
      (continuous_sigmaMk.comp b.continuous)⟩
  have hA : ∀ s, h (γA s) = twist (torusRealization.toFun ⟨0, segmentA s⟩) :=
    fun s => (eA _).symm
  have hB : ∀ s, h (γB s) = twist (torusRealization.toFun ⟨1, segmentB s⟩) :=
    fun s => (eB _).symm
  have s1 : torusRealization.toFun ⟨(0 : Fin 2), segmentA 1⟩ =
      torusRealization.toFun ⟨(1 : Fin 2), segmentB 0⟩ := by
    refine Subtype.ext ?_
    change torusMap ⟨0, _⟩ = torusMap ⟨1, _⟩
    rw [torusMap_apply, torusMap_apply, sq_zero, sq_one]
    simp [segmentA, segmentB, mk3]
    norm_num
  have s2 : torusRealization.toFun ⟨(1 : Fin 2), segmentB 1⟩ =
      torusRealization.toFun ⟨(0 : Fin 2), segmentA 0⟩ := by
    refine Subtype.ext ?_
    change torusMap ⟨1, _⟩ = torusMap ⟨0, _⟩
    rw [torusMap_apply, torusMap_apply, sq_zero, sq_one]
    simp [segmentA, segmentB, mk3, ang_zero, ang_one]
  have c1 : γA 1 = γB 0 := h.injective (by rw [hA, hB, s1])
  have c2 : γB 1 = γA 0 := h.injective (by rw [hA, hB, s2])
  have inv := dAng_add_dAng_of_homotopic
    (⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩ :
      C(torusPunctured.carrier, Circle)) hh' γA γB c1 c2
  simp only [ContinuousMap.coe_mk] at inv
  have lhsA : (fun s => (h (γA s)).1.1) =
      fun s => (twist (torusRealization.toFun ⟨0, segmentA s⟩)).1.1 :=
    funext fun s => congrArg (fun z : torusPunctured.carrier => z.1.1) (hA s)
  have lhsB : (fun s => (h (γB s)).1.1) =
      fun s => (twist (torusRealization.toFun ⟨1, segmentB s⟩)).1.1 :=
    funext fun s => congrArg (fun z : torusPunctured.carrier => z.1.1) (hB s)
  rw [lhsA, lhsB, dAng_fst_twist_face, dAng_fst_twist_face] at inv
  have rA : (fun s => (γA s).1.1) =
      fun s => (torusRealization.toFun ⟨ν.symm 0, a s⟩).1.1 := rfl
  have rB : (fun s => (γB s).1.1) =
      fun s => (torusRealization.toFun ⟨ν.symm 1, b s⟩).1.1 := rfl
  rw [rA, rB, dAng_fst_face, dAng_fst_face] at inv
  have m1 : (sq (ν.symm 0) (a 1).1).1 = (sq (ν.symm 1) (b 0).1).1 :=
    sq_fst_eq_of_toFun_eq (j := 1) (by decide)
      ((hφA _ 1).2 (by simp [segmentA, mk3])) ((hφB _ 1).2 (by simp [segmentB, mk3])) c1
  have m2 : (sq (ν.symm 1) (b 1).1).1 = (sq (ν.symm 0) (a 0).1).1 :=
    sq_fst_eq_of_toFun_eq (j := 2) (by decide)
      ((hφB _ 2).2 (by simp [segmentB, mk3])) ((hφA _ 2).2 (by simp [segmentA, mk3])) c2
  rw [m1, m2] at inv
  have v : 2 * π * ((sq 0 (segmentA 1).1).1 + (sq 0 (segmentA 1).1).2) -
      2 * π * ((sq 0 (segmentA 0).1).1 + (sq 0 (segmentA 0).1).2) +
      (2 * π * ((sq 1 (segmentB 1).1).1 + (sq 1 (segmentB 1).1).2) -
        2 * π * ((sq 1 (segmentB 0).1).1 + (sq 1 (segmentB 0).1).2)) = 2 * π := by
    simp [sq_zero, sq_one, segmentA, segmentB, mk3]
    ring
  rw [v] at inv
  have := pi_pos
  linarith

end TorusTriangulation
