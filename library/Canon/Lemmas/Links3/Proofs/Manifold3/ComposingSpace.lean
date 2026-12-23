import Canon.Lemmas.Links3.Proofs.Manifold3.TorusEndedManifold
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.Pants
import Canon.Published3.Manifold3.ComposingSpace

/-!
# Cable spaces are composing spaces

The proofs about Seiberg–Witten invariants cut a link exterior into pieces that lie in solid tori:
a solid torus, with its outer end, and a cable space, which is a solid torus less the cores of
thinner solid tori parallel to its core.  These pieces are official composing spaces.

## Main results

* `Published3.Links.ComposingSpaces.exists_composingSpace_solidPiece`: a solid torus is a composing
  space without holes.
* `Published3.Links.ComposingSpaces.exists_composingSpace_cableSpace_iff`: the coordinates of a
  cable space are those of a composing space if and only if its holes are round.
* `Published3.Links.ComposingSpaces.exists_composingSpace_straight`,
  `Published3.Links.ComposingSpaces.exists_composingSpace_pants`: the holes in the proofs are round.
-/

noncomputable section

namespace Published3.Links.ComposingSpaces

open Filter SeibergWitten.TorsionSide Set
open scoped Manifold ContDiff Topology

variable {A : TorusManifold} {n k : ℕ} (T : TorusTubes A n) (i : Fin n) (ρ : EndProfile)

/-- The outer end of the circle times the plane consists of circles that grow to infinity. -/
theorem exists_outerCoordinates_eq : ∃ r : ℝ → ℝ, Tendsto r atTop atTop ∧
    ∀ (u v : Circle) t, outerCoordinates ρ ((u, v), t) = (u, r t • (v : ℂ)) := by
  refine ⟨fun t => Real.exp (-ρ.toFun (-t)), Real.tendsto_exp_atTop.congr' ?_, fun _ _ _ => rfl⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [ρ.apply_of_nonpos _ (neg_nonpos.2 ht), neg_neg]

/-- **One solid torus** is a composing space without holes. -/
theorem exists_composingSpace_solidPiece :
    ∃ C : (TorusEnds.equiv (T.solidPiece i ρ)).2.ComposingSpace 0,
      ∀ q, C.coord (T.solidLift i q) = q := by
  let e : Circle × ℂ ≃ₜ T.solidOpens i :=
    (T.isOpenEmbedding_solidLift i).isEmbedding.toHomeomorphOfSurjective (T.surjective_solidLift i)
  have he : IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ e.symm :=
    isLocalDiffeomorph_of_comp_left e.symm.continuous (T.isLocalDiffeomorph_solidLift i) (by
      rw [show T.solidLift i ∘ e.symm = id from funext e.apply_symm_apply]
      exact (Diffeomorph.refl (𝓡 3) (T.solidOpens i) ∞).isLocalDiffeomorph)
  obtain ⟨r, hr, h⟩ := exists_outerCoordinates_eq ρ
  exact ⟨{
    hole := ⟨fun j => j.elim0, fun j => j.elim0⟩
    coord := e.symm
    injective_coord := e.symm.injective
    isLocalDiffeomorph_coord := he
    range_coord := e.symm.surjective.range_eq.trans (eq_univ_of_forall fun _ j => j.elim0).symm
    endEquiv := .ofUnique _ (Fin 1)
    coord_outerEnd := ⟨r, hr, fun u v t => (e.symm_apply_apply _).trans (h u v t)⟩
    coord_holeEnd := fun j => j.elim0 }, e.symm_apply_apply⟩

/-- The outer end of a cable space and the ends at its holes. -/
def cableEnds (P : PlanePattern k) : Option (Fin k) ≃ Fin (T.cableSpace i ρ P).numEnds :=
  (Equiv.optionEquivSumPUnit.{0} _).trans
    (((Equiv.refl _).sumCongr (Equiv.ofUnique PUnit (Fin 1))).trans finSumFinEquiv)

/-- **The cable space** is a composing space, in its coordinates in the product of the circle and
the plane, if and only if its holes are round. -/
theorem exists_composingSpace_cableSpace_iff (P : PlanePattern k) :
    (∃ C : (TorusEnds.equiv (T.cableSpace i ρ P)).2.ComposingSpace k,
      C.coord = T.cableCoords i ρ P) ↔
      ∀ j, ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧
        ∀ (v : Circle) t, P.plug j (Real.exp (-t) • (v : ℂ)) = P.plug j 0 + r t • (v : ℂ) := by
  obtain ⟨r₀, hr₀, h₀⟩ := exists_outerCoordinates_eq ρ
  constructor
  · rintro ⟨C, hC⟩ j
    have hj (p) : C.coord ((T.cableSpace i ρ P).torusEnd (finSumFinEquiv (.inl j)) p) =
        P.plugMap j (coreCoordinates p) := by
      rw [hC]
      exact T.cableCoords_innerEnd i ρ P j p
    obtain ⟨x, hx⟩ := C.endEquiv.surjective (finSumFinEquiv (.inl j))
    cases x with
    | none =>
      obtain ⟨r, hr, h⟩ := C.coord_outerEnd
      rw [hx] at h
      obtain ⟨t, ht⟩ := (hr.eventually_ge_atTop 1).exists
      have h1 := P.norm_lt j (coreCoordinates ((1, 1), t)).2
      rw [show P.plug j (coreCoordinates ((1, 1), t)).2 = r t • ((1 : Circle) : ℂ) from
        congrArg Prod.snd ((hj _).symm.trans (h 1 1 t)), norm_smul, Circle.norm_coe, mul_one] at h1
      linarith [le_abs_self (r t), Real.norm_eq_abs (r t)]
    | some j' =>
      obtain ⟨r, hr, h⟩ := C.coord_holeEnd j'
      rw [hx] at h
      have h1 (v : Circle) (t : ℝ) :
          P.plug j (Real.exp (-t) • (v : ℂ)) = C.hole j' + r t • (v : ℂ) :=
        congrArg Prod.snd ((hj _).symm.trans (h 1 v t))
      have h2 : Tendsto (fun t : ℝ => P.plug j (Real.exp (-t) • ((1 : Circle) : ℂ))) atTop
          (𝓝 (P.plug j 0)) := by
        refine ((P.contDiff j).continuous.tendsto 0).comp ?_
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).smul_const ((1 : Circle) : ℂ)
      have h3 : Tendsto (fun t : ℝ => C.hole j' + r t • ((1 : Circle) : ℂ)) atTop
          (𝓝 (C.hole j')) := by
        simpa using ((hr.mono_right nhdsWithin_le_nhds).smul_const ((1 : Circle) : ℂ)).const_add
          (C.hole j')
      rw [tendsto_nhds_unique h2 (h3.congr fun t => (h1 1 t).symm)]
      exact ⟨r, hr, h1⟩
  · intro h
    choose r hr h using h
    exact ⟨{
      hole := ⟨fun j => P.plug j 0, fun i j hij => (P.eq_and_eq _ _ _ _ hij).1⟩
      coord := T.cableCoords i ρ P
      injective_coord := (T.isOpenEmbedding_cableCoords i ρ P).injective
      isLocalDiffeomorph_coord := T.isLocalDiffeomorph_cableCoords i ρ P
      range_coord := T.range_cableCoords i ρ P
      endEquiv := cableEnds T i ρ P
      coord_outerEnd := ⟨r₀, hr₀, fun u v t => (T.cableCoords_outerEnd i ρ P _).trans (h₀ u v t)⟩
      coord_holeEnd := fun j => ⟨r j, hr j, fun u v t =>
        (T.cableCoords_innerEnd i ρ P j _).trans (Prod.ext rfl (h j v t))⟩ }, rfl⟩

/-- A hole is round if it is a copy of the unit disc, up to a similarity. -/
theorem exists_radius {f : ℂ → ℂ} {c : ℂ} {s : ℝ} (hs : 0 < s)
    (hf : ∀ w, f w = c + s • Clasper.discShrink w) : ∃ r : ℝ → ℝ, Tendsto r atTop (𝓝[>] 0) ∧
      ∀ (v : Circle) t, f (Real.exp (-t) • (v : ℂ)) = f 0 + r t • (v : ℂ) := by
  refine ⟨fun t => s * ((√(1 + Real.exp (-t) ^ 2))⁻¹ * Real.exp (-t)), tendsto_nhdsWithin_iff.2
    ⟨?_, .of_forall fun t => mem_Ioi.2 (by positivity)⟩, fun v t => ?_⟩
  · have h : ContinuousAt (fun x : ℝ => s * ((√(1 + x ^ 2))⁻¹ * x)) 0 := by
      fun_prop (disch := simp)
    simpa [Function.comp_def] using h.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero
  · rw [hf, hf, Clasper.discShrink_zero, smul_zero, add_zero, Clasper.discShrink,
      OpenPartialHomeomorph.univUnitBall_apply, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_eq_abs, Real.abs_exp, smul_smul, smul_smul, mul_assoc]

/-- The cable space with `k` holes in a row is a composing space. -/
theorem exists_composingSpace_straight :
    ∃ C : (TorusEnds.equiv (T.cableSpace i ρ (.straight k))).2.ComposingSpace k,
      C.coord = T.cableCoords i ρ (.straight k) :=
  (exists_composingSpace_cableSpace_iff T i ρ _).2 fun j => exists_radius
    (mul_pos (by positivity) (Knot.Tube.cableRadius_pos j)) fun _ => rfl

/-- The cable space with a hole at the core and one beside it is a composing space. -/
theorem exists_composingSpace_pants :
    ∃ C : (TorusEnds.equiv (T.cableSpace i ρ .pants)).2.ComposingSpace 2,
      C.coord = T.cableCoords i ρ .pants := by
  refine (exists_composingSpace_cableSpace_iff T i ρ _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact exists_radius (c := 0) (by norm_num : (0 : ℝ) < 1 / 4) fun w => (zero_add _).symm
  · exact exists_radius (c := (1 / 3 : ℝ) • 1) (by norm_num : (0 : ℝ) < 1 / 3 * (1 / 4)) fun w =>
      (smul_add _ _ _).trans (by rw [smul_smul])

end Published3.Links.ComposingSpaces
